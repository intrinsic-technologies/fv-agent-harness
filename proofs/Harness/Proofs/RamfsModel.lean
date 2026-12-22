import Harness.Proofs.FileReadWrite
import Harness.Spec.Channel.Harness.Workspace.Versions

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.Low
open X86.Machine Kernel.Spec.Platform
open Device Loop Channel
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart)

namespace Ramfs
open _root_.JobChannel.Harness (chunkMax)
open JobChannel.Harness.Workspace (fragment slice splice splice_byte applyEdit)

variable {m m' : Ram} {i u : Slot} {off done len : Nat} {src dst : Nat → Word}
  {data : List UInt8}

def inodeBytes (m : Ram) (i : Slot) : List UInt8 :=
  List.ofFn fun j : Fin (fileSize m i) => ramfsByte m i j.val

def buffer (m : Ram) (src : Nat → Word) (n : Nat) : List UInt8 :=
  List.ofFn fun j : Fin n => ramReadByte m (src j.val)

theorem inodeBytes_length (m : Ram) (i : Slot) : (inodeBytes m i).length = fileSize m i := by
  simp [inodeBytes]

theorem inodeBytes_at {j : Nat} (lt : j < fileSize m i) :
    (inodeBytes m i)[j]? = some (ramfsByte m i j) := by
  rw [List.getElem?_eq_getElem (by rw [inodeBytes_length]; exact lt)]
  simp [inodeBytes]

theorem buffer_at {j : Nat} (lt : j < len) :
    (buffer m src len)[j]? = some (ramReadByte m (src j)) := by
  rw [List.getElem?_eq_getElem (by simpa [buffer] using lt)]
  simp [buffer]

theorem ReadPages.refines_slice (h : ReadPages m m' i dst off 0 (readLen m i off len)) :
    buffer m' dst (readLen m i off len) = slice (inodeBytes m i) off len := by
  have size : (slice (inodeBytes m i) off len).length = readLen m i off len := by
    simp [slice,readLen,inodeBytes_length]
  apply List.ext_getElem
  · rw [size]; simp [buffer]
  intro j hj hj'
  rw [size] at hj'
  have byte := h.byte j hj'
  rw [Nat.zero_add] at byte
  simp only [buffer,List.getElem_ofFn,slice,List.getElem_take,List.getElem_drop,inodeBytes]
  exact congrArg (fun x : Option UInt8 => x.getD 0) byte

theorem splice_length (old data : List UInt8) (off : Nat) :
    (splice old off data).length = max old.length (off+data.length) := by
  simp only [splice,List.length_append,List.length_take,List.length_replicate,List.length_drop]
  omega

theorem ramfsWrite_splice (w : WritePages m m' i src off done) (inv : RamfsInvariants m) :
    inodeBytes m' i = splice (inodeBytes m i) off (buffer m src done) := by
  have bl : (buffer m src done).length = done := by simp [buffer]
  have sl : (splice (inodeBytes m i) off (buffer m src done)).length = fileSize m' i := by
    rw [splice_length, inodeBytes_length, bl, w.endPos]
  apply List.ext_getElem?
  intro pos
  by_cases inside : pos < fileSize m' i
  · rw [inodeBytes_at inside,splice_byte,inodeBytes_length,bl]
    rw [w.endPos] at inside
    rw [(WritePages.byte_spec w inv).1 pos inside]
    by_cases before : pos < off
    · rw [ite_eq_left before, ite_eq_left before]
      by_cases hole : fileSize m i ≤ pos
      · rw [ite_eq_left hole, ite_eq_left hole]
      rw [ite_eq_right hole, ite_eq_right hole, inodeBytes_at (by omega)]
    · rw [ite_eq_right before, ite_eq_right before]
      by_cases payload : pos < off + done
      · rw [ite_eq_left payload, ite_eq_left payload, buffer_at (by omega)]
      rw [ite_eq_right payload, ite_eq_right payload, inodeBytes_at (by omega)]
  · rw [List.getElem?_eq_none (by rw [inodeBytes_length]; omega),
        List.getElem?_eq_none (by rw [sl]; omega)]

theorem ramfsWrite_other (w : WritePages m m' i src off done) (inv : RamfsInvariants m)
    (ne : u ≠ i) : inodeBytes m' u = inodeBytes m u := by
  apply List.ext_getElem
  · rw [inodeBytes_length, inodeBytes_length, w.otherSize u ne]
  intro pos _ lt
  rw [inodeBytes_length] at lt
  simp only [inodeBytes,List.getElem_ofFn]
  exact (WritePages.byte_spec w inv).2.1 u ne pos (Nat.lt_of_lt_of_le lt (inv.size u))

theorem buffer_fragment (input : buffer m src len = data) (hd : done ≤ len)
    (cap : done ≤ chunkMax) : buffer m src done = fragment data done := by
  subst data
  rw [fragment,Nat.min_eq_left cap]
  apply List.ext_getElem
  · simp [buffer,Nat.min_eq_left hd]
  intro j _ _
  simp [buffer]

theorem WritePages.refines_patch (w : WritePages m m' i src off done)
    (inv : RamfsInvariants m) (input : buffer m src len = data)
    (hd : done ≤ min len chunkMax) (files : Harness.Workspace.Store)
    (id : Harness.Workspace.Inode) (atId : files id = inodeBytes m i) :
    inodeBytes m' i = applyEdit files (.patch id off (fragment data done)) id ∧
    (∀ u, u ≠ i → inodeBytes m' u = inodeBytes m u) ∧ RamfsInvariants m' := by
  refine ⟨?_, fun _ h => ramfsWrite_other w inv h, w.preserve inv⟩
  rw [ramfsWrite_splice w inv, buffer_fragment input (by omega) (by omega)]
  simp [applyEdit,Harness.Workspace.put,atId]

end Ramfs

namespace Ramfs
open _root_.JobChannel.Harness (chunkMax)
open Startup Startup.Window
open JobChannel.Harness.Workspace (fragment slice splice applyEdit)
variable {r : KernelRun} {k l t n : Nat} {root ret off len buf asked : Word} {slot : Fin 16}
  {fd : Fin 32} {idx : Fin 128} {i : Slot} {live : Present} {d : Harness.Pipe}

theorem ramfsRead_refines_read {io : KernelBuffer} (o : Ordinary r) (h : Entering r k root 0x203380 ret 7)
    (space : Space (r.state k).cpu.external (reg (stage r k) 4) 9)
    (res : Resident (r.state k).cpu.external) (map : Direct.Mapped r k root)
    (poolOk : ReadPool (r.state k).cpu.external) (inv : RamfsInvariants (r.state k).cpu.external)
    (arg : lo (stage r k) 7 = BitVec.ofNat 32 i.val) (si : reg (stage r k) 6 = off)
    (dx : reg (stage r k) 2 = io.base) (cx : reg (stage r k) 1 = len)
    (area : Clearable (r.state k).cpu.external io.base
      (readLen (r.state k).cpu.external i off.toNat len.toNat)) :
    let n := readLen (r.state k).cpu.external i off.toNat len.toNat
    ∃ t, SyscallResult r k t root ret (reg (stage r k) 4) (num n)
        (BufferMask io (reg (stage r k) 4) 0 n) ∧
      buffer (r.state t).cpu.external io.byte n =
        slice (inodeBytes (r.state k).cpu.external i) off.toNat len.toNat ∧
      RamfsInvariants (r.state t).cpu.external := by
  obtain ⟨t,result,pages⟩ := ramfs_read_kernel (io:=io) o h space res map poolOk inv arg si dx cx area
  have hi := h.stack.words.first.hi
  have := io.low
  have := io.high
  have := inv.size i
  have cap : readLen (r.state k).cpu.external i off.toNat len.toNat ≤ 8388608 := by unfold readLen; omega
  have eq : SameDisk (r.state t).cpu.external (r.state k).cpu.external := by
    refine ⟨fun x hx => result.flow.frame x (.inl (by omega)) ?_,
      fun x hx => result.flow.frame x (.inr hx) ?_⟩
    · unfold BufferMask StackPart; omega
    · unfold remoteByte at hx; unfold BufferMask StackPart; omega
  exact ⟨t,result,pages.refines_slice,eq.filesystem.inv inv⟩

theorem FileReadResult.slice (result : FileReadResult r k t root ret slot idx i buf
    (requestedRead (r.state k).cpu.external idx i n)) :
    buffer (r.state t).cpu.external (Transfer.userByte slot buf)
        (requestedRead (r.state k).cpu.external idx i n) =
      slice (inodeBytes (r.state k).cpu.external i) (filePosition (r.state k).cpu.external idx).toNat n := by
  apply List.ext_getElem
  · simp [buffer,Harness.Workspace.slice,requestedRead,readLen,inodeBytes_length]
  intro j hj _
  simp only [buffer,List.length_ofFn] at hj
  simp only [buffer,List.getElem_ofFn,Harness.Workspace.slice,List.getElem_take,List.getElem_drop,inodeBytes]
  exact congrArg (fun x : Option UInt8 => x.getD 0) (result.bytes j hj)

theorem sysRead_refines_read (o : Ordinary r)
    (s : FileEntry r k root ret false 12 slot fd idx buf asked)
    (ok : flagsWord (r.state k).cpu.external idx &&& 3 ≠ 1)
    (which : ofileIdx (r.state k).cpu.external idx = BitVec.ofNat 32 i.val)
    (ctx : Transfer.CopyContext r k root slot live buf (amount asked))
    (area : Pipes.Area (r.state k).cpu.external d)
    (res : Resident (r.state k).cpu.external)
    (pages : ReadPool (r.state k).cpu.external) (inv : RamfsInvariants (r.state k).cpu.external) :
    let pos := (filePosition (r.state k).cpu.external idx).toNat
    let n := readLen (r.state k).cpu.external i pos (min asked.toNat chunkMax)
    ∃ t, FileReadResult r k t root ret slot idx i buf n ∧
      buffer (r.state t).cpu.external (Transfer.userByte slot buf) n =
        ((inodeBytes (r.state k).cpu.external i).drop pos).take (min asked.toNat chunkMax) ∧
      (Pipes.Frames r k 0 → Pipes.Waits r k 0 (t-k)) := by
  obtain ⟨t,result,waits⟩ := sys_read_file o s ok which ctx area res pages inv
  exact ⟨t,result,result.slice,waits⟩

end Ramfs

namespace Ramfs
open _root_.JobChannel.Harness (chunkMax)
open JobChannel.Harness.Workspace (fragment slice splice applyEdit)
variable {r : KernelRun} {k l t n len done : Nat} {root ret buf sp asked : Word} {slot : Fin 16}
  {idx : Fin 128} {i : Slot} {m m' : Ram}

theorem SameFilesystem.contents (s : SameFilesystem m' m) (inv : RamfsInvariants m)
    (pages : ReadPool m) (i : Slot) : inodeBytes m' i = inodeBytes m i := by
  apply List.ext_getElem
  · rw [inodeBytes_length,inodeBytes_length,s.size]
  intro j _ hj
  rw [inodeBytes_length] at hj
  simp only [inodeBytes,List.getElem_ofFn]
  exact s.byte inv pages i hj

theorem WriteEntry.payload (a : WriteEntry r k n l root ret slot idx i buf len)
    (count : done ≤ len) :
    buffer (r.state l).cpu.external Pipes.scratch done =
      fragment (buffer (r.state k).cpu.external (Transfer.userByte slot buf) len) done := by
  have cap : done ≤ chunkMax := Nat.le_trans count a.cap
  rw [←buffer_fragment (m:=(r.state k).cpu.external) (src:=Transfer.userByte slot buf) rfl count cap]
  apply List.ext_getElem
  · simp [buffer]
  intro j hj _
  simp only [buffer,List.length_ofFn] at hj
  simp only [buffer,List.getElem_ofFn]
  exact congrArg (fun x : Option UInt8 => x.getD 0) (a.bytes j (by omega))

private theorem pool_after_write {src : Nat → Word} {off : Nat} {P : Word → Prop}
    (w : WritePages (r.state l).cpu.external (r.state t).cpu.external i src off done)
    (p : ReadPool (r.state l).cpu.external) (f : Flow r l t P) :
    ReadPool (r.state t).cpu.external := by
  refine ⟨⟨p.boot.lo,p.boot.hi,fun j hj => f.live _ (.inl ?_) (p.boot.live j hj)⟩,?_⟩
  · rw [Pipes.small_add (by change 0x20d000+j < 0x1600000; omega)]
    change 0x20d000+j < 0x1600000; omega
  · intro b nz le j hj
    rw [capacity,w.words] at le
    have page := p.pages b nz le j hj
    have eq : blockAddr (r.state t).cpu.external b j = blockAddr (r.state l).cpu.external b j := by
      rw [blockAddr,w.physBase]; rfl
    rw [eq]
    exact ⟨page.1,page.2.1,f.live _ (.inr (.inr page.1)) page.2.2⟩

theorem sysWrite_refines_patch (o : Ordinary r)
    (a : WriteEntry r k n l root ret slot idx i buf len)
    (back : SyscallResult r l t root 0x20283e (reg (stage r l) 4) (num done)
      (WriteKernelMask (reg (stage r l) 4)))
    (w : WritePages (r.state l).cpu.external (r.state t).cpu.external i Pipes.scratch
      (writePosition (r.state k).cpu.external idx i).toNat done)
    (count : done ≤ len) (inv : RamfsInvariants (r.state k).cpu.external)
    (pages : ReadPool (r.state k).cpu.external)
    (files : Harness.Workspace.Store) (id : Harness.Workspace.Inode)
    (same : files id = inodeBytes (r.state k).cpu.external i) :
    let off := (writePosition (r.state k).cpu.external idx i).toNat
    let data := buffer (r.state k).cpu.external (Transfer.userByte slot buf) len
    ∃ u, FileWriteResult r k u root ret idx i (num done) ∧
      inodeBytes (r.state u).cpu.external i = applyEdit files (.patch id off (fragment data done)) id ∧
      (∀ j, j ≠ i → inodeBytes (r.state u).cpu.external j = inodeBytes (r.state k).cpu.external j) ∧
      RamfsInvariants (r.state u).cpu.external := by
  obtain ⟨u,exit,flow⟩ := a.finish o back
  have final := fs_position (sp:=0x1200000) (idx:=idx)
    (flow.allow (fun _ hx => .inr hx)) (by decide)
  have start := a.initial
  have pre := start.inv inv
  have post := w.preserve pre
  have pool := pool_after_write w (start.pages pages) back.flow
  refine ⟨u,exit,?_,?_,final.inv post⟩
  · rw [final.contents post pool,ramfsWrite_splice w pre,start.contents inv pages,a.payload count]
    simp [applyEdit,Harness.Workspace.put,same]
  · intro j ne
    rw [final.contents post pool,ramfsWrite_other w pre ne,start.contents inv pages]

end Ramfs

namespace Ramfs
open Startup Startup.Window
open JobChannel.Harness.Workspace (fragment slice splice applyEdit)
variable {r : KernelRun} {k l t n len done : Nat} {root ret buf sp asked : Word} {slot : Fin 16}
  {idx : Fin 128} {fd : Fin 32} {i : Slot} {live : Present} {d : Harness.Pipe}

end Ramfs

namespace Ramfs
open _root_.JobChannel.Harness (chunkMax)
open Startup Startup.Window
open JobChannel.Harness.Workspace (fragment slice splice applyEdit)
variable {r : KernelRun} {k l t n len off done : Nat} {root ret buf sp asked : Word} {slot : Fin 16}
  {idx : Fin 128} {fd : Fin 32} {i : Slot} {live : Present} {d : Harness.Pipe} {m m' : Ram}

variable {io : KernelBuffer}

private theorem KernelWrite.poolAfter (w : KernelWrite io r k t root ret i off n done)
    (p : ReadPool (r.state k).cpu.external) : ReadPool (r.state t).cpu.external := by
  have f := w.result.flow
  refine ⟨⟨p.boot.lo,p.boot.hi,fun j hj => f.live _ (.inl ?_) (p.boot.live j hj)⟩,?_⟩
  · rw [Pipes.small_add (by change 0x20d000+j < 0x1600000; omega)]
    change 0x20d000+j < 0x1600000; omega
  · intro b nz le j hj
    rw [capacity,w.bytes.count] at le
    have page := p.pages b nz le j hj
    have eq : blockAddr (r.state t).cpu.external b j = blockAddr (r.state k).cpu.external b j := by
      rw [blockAddr,w.bytes.base]; rfl
    rw [eq]
    exact ⟨page.1,page.2.1,f.live _ (.inr (.inr page.1)) page.2.2⟩

theorem KernelWrite.refines (w : KernelWrite io r k t root ret i off n done)
    (inv : RamfsInvariants (r.state k).cpu.external) (cap : n ≤ chunkMax)
    (files : Harness.Workspace.Store) (id : Harness.Workspace.Inode)
    (atId : files id = inodeBytes (r.state k).cpu.external i) :
    let data := buffer (r.state k).cpu.external io.byte n
    RamfsInvariants (r.state t).cpu.external ∧
      inodeBytes (r.state t).cpu.external i = (if done = 0 then files id
        else applyEdit files (.patch id off (fragment data done)) id) ∧
      ∀ q, q ≠ i → inodeBytes (r.state t).cpu.external q = inodeBytes (r.state k).cpu.external q := by
  dsimp only
  by_cases zero : done = 0
  · obtain ⟨post,_,size,bytes⟩ := w.stopped zero inv
    have eq (q : Slot) : inodeBytes (r.state t).cpu.external q = inodeBytes (r.state k).cpu.external q := by
      apply List.ext_getElem
      · rw [inodeBytes_length,inodeBytes_length,size]
      intro j _ hj
      rw [inodeBytes_length] at hj
      simp only [inodeBytes,List.getElem_ofFn]
      exact bytes q j hj
    rw [ite_eq_left zero]
    exact ⟨post,(eq i).trans atId.symm,fun q _ => eq q⟩
  · rw [ite_eq_right zero]
    obtain ⟨patch,others,post⟩ := WritePages.refines_patch (len:=n) (w.pages zero) inv rfl
      (by have := w.le; omega) files id atId
    exact ⟨post,patch,others⟩

theorem ramfsWrite_refines_patch (o : Ordinary r) (h : Entering r k root 0x203470 ret 15)
    (space : Space (r.state k).cpu.external (reg (stage r k) 4) 17)
    (live : Resident (r.state k).cpu.external) (tables : LiveTables (r.state k).cpu.external)
    (map : Direct.Mapped r k root) (buf : Clearable (r.state k).cpu.external io.base n)
    (arg : lo (stage r k) 7 = BitVec.ofNat 32 i.val)
    (si : reg (stage r k) 6 = num off) (dx : reg (stage r k) 2 = io.base)
    (cx : reg (stage r k) 1 = num n) (pos : 0 < n)
    (spec : CanWrite (r.state k).cpu.external i off n) (cap : n ≤ chunkMax)
    (files : Harness.Workspace.Store) (id : Harness.Workspace.Inode)
    (atId : files id = inodeBytes (r.state k).cpu.external i) :
    let data := buffer (r.state k).cpu.external io.byte n
    ∃ t done, KernelWrite io r k t root ret i off n done ∧
      RamfsInvariants (r.state t).cpu.external ∧
      inodeBytes (r.state t).cpu.external i = (if done = 0 then files id
        else applyEdit files (.patch id off (fragment data done)) id) ∧
      ∀ q, q ≠ i → inodeBytes (r.state t).cpu.external q = inodeBytes (r.state k).cpu.external q := by
  obtain ⟨t,done,w⟩ := ramfs_write_kernel (io:=io) o h space live tables map buf arg si dx cx pos spec
  exact ⟨t,done,w,w.refines spec.inv cap files id atId⟩

theorem sysWrite_file_refines_patch (o : Ordinary r)
    (s : FileEntry r k root ret true 18 slot fd idx buf asked)
    (ok : flagsByte (r.state k).cpu.external idx &&& 3 ≠ 0)
    (which : ofileIdx (r.state k).cpu.external idx = BitVec.ofNat 32 i.val)
    (ctx : Transfer.CopyContext r k root slot live buf (amount asked))
    (area : Pipes.Area (r.state k).cpu.external d) (res : Resident (r.state k).cpu.external)
    (pos : 0 < amount asked)
    (spec : CanWrite (r.state k).cpu.external i (writePosition (r.state k).cpu.external idx i).toNat
      (amount asked))
    (files : Harness.Workspace.Store) (id : Harness.Workspace.Inode)
    (same : files id = inodeBytes (r.state k).cpu.external i) :
    let off := (writePosition (r.state k).cpu.external idx i).toNat
    let data := buffer (r.state k).cpu.external (Transfer.userByte slot buf) (amount asked)
    ∃ u done, FileWriteResult r k u root ret idx i (if done = 0 then noSpace else num done) ∧
      done ≤ amount asked ∧ (done < amount asked → Exhausted (r.state u).cpu.external) ∧
      RamfsInvariants (r.state u).cpu.external ∧
      inodeBytes (r.state u).cpu.external i = (if done = 0 then files id
        else applyEdit files (.patch id off (fragment data done)) id) ∧
      ∀ j, j ≠ i → inodeBytes (r.state u).cpu.external j = inodeBytes (r.state k).cpu.external j := by
  obtain ⟨n,l,a⟩ := sys_write_enter o s ok which ctx area res
  obtain ⟨t,done,w⟩ := a.run o ctx res pos spec
  obtain ⟨u,exit,flow⟩ := a.finish o w.result
  have final := fs_position (sp:=0x1200000) (idx:=idx)
    (flow.allow (fun _ hx => .inr hx)) (by decide)
  have start := a.initial
  have pre := start.inv spec.inv
  have atId := same.trans (start.contents spec.inv spec.pages i).symm
  obtain ⟨post,patch,other⟩ := w.refines pre a.cap files id atId
  rw [show syscallBuffer.byte = Pipes.scratch from rfl] at patch
  have pages := w.poolAfter (start.pages spec.pages)
  refine ⟨u,done,exit,w.le,fun lt => final.exhausted (w.exhausted lt),final.inv post,?_,?_⟩
  · rw [final.contents post pages,patch,←buffer_fragment (len:=amount asked) rfl w.le
      (Nat.le_trans w.le a.cap),a.payload w.le]
  · intro j ne
    rw [final.contents post pages,other j ne,start.contents spec.inv spec.pages]

end Ramfs

end JobChannel.HTTPS.Agent.Low

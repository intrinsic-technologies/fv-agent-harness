import Harness.Proofs.HybridCopyFileRead
import Harness.Proofs.HybridCopyFileWrite
import Harness.Proofs.RamfsModel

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

open JobChannel.Harness.Workspace (fragment slice applyEdit)
variable {done off : Nat} {io : KernelBuffer}

theorem FileReadResult.slice (result : FileReadResult r k t root ret pa idx i
    (requestedRead (r.state k).cpu.external idx i n)) :
    buffer (r.state t).cpu.external (HybridCopy.bytes pa)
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
    (ctx : Context r k root slot buf (amount asked) true pa)
    (area : Pipes.Area (r.state k).cpu.external d)
    (res : Ramfs.Resident (r.state k).cpu.external)
    (pages : ReadPool (r.state k).cpu.external) (inv : RamfsInvariants (r.state k).cpu.external) :
    let pos := (filePosition (r.state k).cpu.external idx).toNat
    let n := readLen (r.state k).cpu.external i pos (min asked.toNat chunkMax)
    ∃ t, FileReadResult r k t root ret pa idx i n ∧
      buffer (r.state t).cpu.external (HybridCopy.bytes pa) n =
        ((inodeBytes (r.state k).cpu.external i).drop pos).take (min asked.toNat chunkMax) ∧
      (Pipes.Frames r k 0 → Pipes.Waits r k 0 (t-k)) := by
  obtain ⟨t,result,waits⟩ := sys_read_file o s ok which ctx area res pages inv
  exact ⟨t,result,result.slice,waits⟩

theorem WriteEntry.payload (a : WriteEntry r k n l root ret pa idx i len)
    (count : done ≤ len) :
    buffer (r.state l).cpu.external Pipes.scratch done =
      fragment (buffer (r.state k).cpu.external (HybridCopy.bytes pa) len) done := by
  have cap : done ≤ chunkMax := Nat.le_trans count a.cap
  rw [←buffer_fragment (m:=(r.state k).cpu.external) (src:=HybridCopy.bytes pa) rfl count cap]
  apply List.ext_getElem
  · simp [buffer]
  intro j hj _
  simp only [buffer,List.length_ofFn] at hj
  simp only [buffer,List.getElem_ofFn]
  exact congrArg (fun x : Option UInt8 => x.getD 0) (a.bytes j (by omega))

private theorem poolAfter (w : KernelWrite io r k t root ret i off n done)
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

theorem sysWrite_file_refines_patch (o : Ordinary r)
    (s : FileEntry r k root ret true 18 slot fd idx buf asked)
    (ok : flagsByte (r.state k).cpu.external idx &&& 3 ≠ 0)
    (which : ofileIdx (r.state k).cpu.external idx = BitVec.ofNat 32 i.val)
    (ctx : Context r k root slot buf (amount asked) false pa)
    (area : Pipes.Area (r.state k).cpu.external d) (res : Ramfs.Resident (r.state k).cpu.external)
    (pos : 0 < amount asked)
    (spec : CanWrite (r.state k).cpu.external i (writePosition (r.state k).cpu.external idx i).toNat
      (amount asked))
    (files : Harness.Workspace.Store) (id : Harness.Workspace.Inode)
    (same : files id = inodeBytes (r.state k).cpu.external i) :
    let off := (writePosition (r.state k).cpu.external idx i).toNat
    let data := buffer (r.state k).cpu.external (HybridCopy.bytes pa) (amount asked)
    ∃ u done, FileWriteResult r k u root ret idx i (if done = 0 then noSpace else num done) ∧
      done ≤ amount asked ∧ (done < amount asked → Exhausted (r.state u).cpu.external) ∧
      RamfsInvariants (r.state u).cpu.external ∧ ReadPool (r.state u).cpu.external ∧
      inodeBytes (r.state u).cpu.external i = (if done = 0 then files id
        else applyEdit files (.patch id off (fragment data done)) id) ∧
      ∀ j, j ≠ i → inodeBytes (r.state u).cpu.external j = inodeBytes (r.state k).cpu.external j := by
  obtain ⟨n,l,a⟩ := sys_write_enter o s ok which ctx area res pos
  obtain ⟨t,done,w⟩ := a.run o ctx res pos spec
  obtain ⟨u,exit,flow⟩ := a.finish o w.result
  have final := fs_position (sp:=0x1200000) (idx:=idx)
    (flow.allow (fun _ hx => .inr hx)) (by decide)
  have start := a.initial
  have pre := start.inv spec.inv
  have atId := same.trans (start.contents spec.inv spec.pages i).symm
  obtain ⟨post,patch,other⟩ := w.refines pre a.cap files id atId
  rw [show syscallBuffer.byte = Pipes.scratch from rfl] at patch
  have pages := poolAfter w (start.pages spec.pages)
  refine ⟨u,done,exit,w.le,fun lt => final.exhausted (w.exhausted lt),final.inv post,final.pages pages,?_,?_⟩
  · rw [final.contents post pages,patch,←buffer_fragment (len:=amount asked) rfl w.le
      (Nat.le_trans w.le a.cap),a.payload w.le]
  · intro j ne
    rw [final.contents post pages,other j ne,start.contents spec.inv spec.pages]

end JobChannel.HTTPS.Agent.Low.Transfer.HybridCopy

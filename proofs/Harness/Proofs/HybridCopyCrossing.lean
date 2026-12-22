import Harness.Proofs.HybridCopyHuge
import Harness.Proofs.HybridCopyPipe
import Harness.Proofs.HybridCopyModel
import Harness.Proofs.HybridCopyString
import Harness.Proofs.HybridCopyBase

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
open Pipes (actor Window HoldsBytes)
open Dispatch (PipeWriteMask)
open VmClock (hugePhys)
open Channel Ramfs
open JobChannel.Harness.Workspace (fragment applyEdit)
variable {d : Harness.Pipe} {asked dst : Word} {len : Nat}
  {slot : Fin 16} {idx : Fin 128} {ino : Ramfs.Slot} {fd : Fin 32}

structure Crossing (r : KernelRun) (k : Nat) (root : Word) (who : Fin 16)
    (buf : Word) (n : Nat) : Prop where
  map : Direct.Mapped r k root
  row : BulkRow who (r.state k).cpu.external
  low : hugeVaBase ≤ buf.toNat
  cross : hugeFollowing buf.toNat < buf.toNat+n
  cap : n ≤ chunkMax
  first : HugeLeaf (r.state k).cpu.external who (index buf.toNat)
  second : HugeLeaf (r.state k).cpu.external who (index buf.toNat+1)

theorem Crossing.ofMaps (low : hugeVaBase ≤ buf.toNat) (cross : hugeFollowing buf.toNat < buf.toNat+n)
    (cap : n ≤ chunkMax) (first : VmClock.HugeMapData r k root who (index buf.toNat))
    (second : VmClock.HugeMapData r k root who (index buf.toNat+1))
    (left : memLoad (r.state k).cpu.external (VmClock.hugePde who (index buf.toNat)) 64 =
      hugePhys who (index buf.toNat) ||| 0xe7)
    (right : memLoad (r.state k).cpu.external (VmClock.hugePde who (index buf.toNat+1)) 64 =
      hugePhys who (index buf.toNat+1) ||| 0xe7) :
    Crossing r k root who buf n :=
  ⟨first.direct,first.row,low,cross,cap,HugeLeaf.ofMap first left,HugeLeaf.ofMap second right⟩

theorem Crossing.context {write : Bool} (c : Crossing r k root who buf n) :
    Context r k root who buf n write (physical who buf.toNat) :=
  Context.ofHugePair c.map c.row c.low c.cap c.first (fun _ => c.second)

def cut (buf : Word) := hugeFollowing buf.toNat - buf.toNat

theorem Crossing.parts (c : Crossing r k root who buf n) :
    0 < cut buf ∧ cut buf < n ∧
    bytes (physical who buf.toNat) (cut buf) = hugePhys who (index buf.toNat+1) := by
  have low := c.low
  have cross := c.cross
  have nxt : buf.toNat + cut buf = hugeFollowing buf.toNat := by
    unfold cut hugeFollowing hugePageSize
    omega
  have pos : 0 < cut buf := by
    unfold cut hugeFollowing hugePageSize
    omega
  have idx : index (hugeFollowing buf.toNat) = index buf.toNat + 1 := by
    unfold index hugeVaBase hugePageSize hugeFollowing
    unfold hugePageSize
    unfold hugeVaBase at low
    omega
  have zero : hugeFollowing buf.toNat % hugePageSize = 0 := by
    unfold hugeFollowing hugePageSize
    omega
  refine ⟨pos,by omega,?_⟩
  rw [←physical_add low,nxt,physical_eq (by omega),idx,zero]
  exact BitVec.add_zero _

theorem Crossing.fromUser (c : Crossing r k root who buf n) (o : Ordinary r)
    (a : AtCall r k root 0x205970 ret sp (Roles.procAddr who) 0x629980 buf (num n))
    (low : ret.toNat < 2^32) (room : Space (r.state k).cpu.external sp 11)
    (area : Pipes.Area (r.state k).cpu.external d) :
    let l := k+(295+5*n)
    Pipes.Back r k l root ret sp ∧ reg (stage r l) 0 = 0 ∧
      Moved r k l (bytes (physical who buf.toNat)) Pipes.scratch n (StackPart sp) := by
  rw [←(crossCost c.low c.cross).2.2]
  exact copy_from_user o a low room c.context area (Nat.lt_trans c.parts.1 c.parts.2.1) c.cap

theorem Crossing.toUser (c : Crossing r k root who buf n) (o : Ordinary r)
    (a : AtCall r k root 0x205b90 ret sp (Roles.procAddr who) buf 0x629980 (num n))
    (low : ret.toNat < 2^32) (room : Space (r.state k).cpu.external sp 11)
    (area : Pipes.Area (r.state k).cpu.external d) :
    let l := k+(295+5*n)
    Pipes.Back r k l root ret sp ∧ reg (stage r l) 0 = 0 ∧
      Moved r k l Pipes.scratch (bytes (physical who buf.toNat)) n (StackPart sp) := by
  rw [←(crossCost c.low c.cross).2.2]
  exact copy_to_user o a low room c.context area (Nat.lt_trans c.parts.1 c.parts.2.1) c.cap

theorem Crossing.string (c : Crossing r k root who buf n) (o : Ordinary r)
    (a : AtCall r k root 0x205db0 ret sp (Roles.procAddr who) dst buf (num n))
    (low : ret.toNat < 2^32) (room : Space (r.state k).cpu.external sp 9)
    (dest : RamfsPath.CharBuffer (r.state k).cpu.external dst n)
    (firstNZ : ∀ j < cut buf,
      memLoad (r.state k).cpu.external (bytes (physical who buf.toNat) j) 8 ≠ 0) :
    ∃ l count, cut buf < count ∧ count ≤ n ∧
      SyscallResult r k l root ret sp (reg (stage r l) 0) (RamfsPath.StrMask sp dst count) ∧
      StringOutcome (r.state k).cpu.external (r.state l).cpu.external
        (physical who buf.toNat) dst n count (reg (stage r l) 0) := by
  obtain ⟨l,count,le,back,out⟩ := copy_str_from_user o a low room c.context dest
  refine ⟨l,count,?_,le,back,out⟩
  generalize reg (stage r l) 0 = val at out
  cases out with
  | done _ _ term _ =>
    exact Nat.lt_succ_of_le (Nat.le_of_not_lt fun lt => firstNZ _ lt term)
  | exhausted _ => exact c.parts.2.1

theorem Crossing.writePipe {data : List UInt8}
    (c : Crossing r (k+n) root (actor d true) buf data.length)
    (h : Syscall r (k+n) root ret d true buf asked) (o : Ordinary r)
    (w : Window r k n d) (route : decision r (k+n) d true asked = .copy data.length)
    (src : HoldsBytes (r.state (k+n)).cpu.external (physical (actor d true) buf.toNat) data) :
    let u := afterWrite n (295 + 5 * data.length)
    Flow r (k+n) (k + (logSend u data.length + 6))
      (PipeWriteMask (reg (stage r (k+n)) 4) d) ∧
      Pipes.Receipt r k n (logSend u data.length) (logSend u data.length+6)
        root ret (num data.length) d (.send d data) := by
  rw [←(crossCost c.low c.cross).2.2]
  exact sys_write_pipe h o w route c.context src

theorem Crossing.readPipe (c : Crossing r (k+n) root (actor d false) buf len)
    (h : Syscall r (k+n) root ret d false buf asked) (o : Ordinary r)
    (w : Window r k n d) (route : decision r (k+n) d false asked = .copy len) :
    let pa := physical (actor d false) buf.toNat
    let u := afterRead n 77 (295 + 5 * len) len
    Flow r (k+n) (k + (u + 19)) (PipeReadMask (reg (stage r (k+n)) 4) d pa len) ∧
      Received r k n u root ret pa d len := by
  rw [←(crossCost c.low c.cross).2.1,←(crossCost c.low c.cross).2.2]
  exact sys_read_pipe h o w route c.context

theorem Crossing.readFile (c : Crossing r k root slot buf (amount asked)) (o : Ordinary r)
    (s : FileEntry r k root ret false 12 slot fd idx buf asked)
    (ok : flagsWord (r.state k).cpu.external idx &&& 3 ≠ 1)
    (which : ofileIdx (r.state k).cpu.external idx = BitVec.ofNat 32 ino.val)
    (area : Pipes.Area (r.state k).cpu.external d)
    (res : Ramfs.Resident (r.state k).cpu.external)
    (pages : ReadPool (r.state k).cpu.external) (inv : RamfsInvariants (r.state k).cpu.external)
    (full : requestedRead (r.state k).cpu.external idx ino (amount asked) = amount asked) :
    let pos := (filePosition (r.state k).cpu.external idx).toNat
    let pa := physical slot buf.toNat
    ∃ t, FileReadResult r k t root ret pa idx ino (amount asked) ∧
      buffer (r.state t).cpu.external (bytes pa) (amount asked) =
        ((inodeBytes (r.state k).cpu.external ino).drop pos).take (amount asked) ∧
      (Pipes.Frames r k 0 → Pipes.Waits r k 0 (t-k)) := by
  obtain ⟨t,result,waits⟩ := sys_read_file o s ok which c.context area res pages inv
  have payload := result.slice
  rw [full] at result payload
  exact ⟨t,result,payload,waits⟩

theorem Crossing.writeFile (c : Crossing r k root slot buf (amount asked)) (o : Ordinary r)
    (s : FileEntry r k root ret true 18 slot fd idx buf asked)
    (ok : flagsByte (r.state k).cpu.external idx &&& 3 ≠ 0)
    (which : ofileIdx (r.state k).cpu.external idx = BitVec.ofNat 32 ino.val)
    (area : Pipes.Area (r.state k).cpu.external d) (res : Ramfs.Resident (r.state k).cpu.external)
    (spec : CanWrite (r.state k).cpu.external ino (writePosition (r.state k).cpu.external idx ino).toNat
      (amount asked))
    (files : Harness.Workspace.Store) (id : Harness.Workspace.Inode)
    (same : files id = inodeBytes (r.state k).cpu.external ino) :
    let off := (writePosition (r.state k).cpu.external idx ino).toNat
    let data := buffer (r.state k).cpu.external (bytes (physical slot buf.toNat)) (amount asked)
    ∃ u done, FileWriteResult r k u root ret idx ino (if done = 0 then noSpace else num done) ∧
      done ≤ amount asked ∧ (done < amount asked → Exhausted (r.state u).cpu.external) ∧
      RamfsInvariants (r.state u).cpu.external ∧ ReadPool (r.state u).cpu.external ∧
      inodeBytes (r.state u).cpu.external ino = (if done = 0 then files id
        else applyEdit files (.patch id off (fragment data done)) id) ∧
      ∀ j, j ≠ ino → inodeBytes (r.state u).cpu.external j = inodeBytes (r.state k).cpu.external j :=
  sysWrite_file_refines_patch o s ok which c.context area res
    (Nat.lt_trans c.parts.1 c.parts.2.1) spec files id same

end JobChannel.HTTPS.Agent.Low.Transfer.HybridCopy

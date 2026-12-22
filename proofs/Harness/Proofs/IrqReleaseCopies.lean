import Harness.Proofs.IrqStorageFile

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3200000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Release
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Harness.Spec.Runtime
open Low Low.Channel Low.RamfsPath Low.Transfer.HybridCopy
open Low.Sched (M)
open _root_.JobChannel.Harness (chunkMax)

structure ScheduledCopies (v : Irq.View) : Prop where
  fromUser : ∀ {k n : Nat} {sp ret root pa buf : Word} {who : Fin 16} {pipe : Harness.Pipe}
    (_a : Irq.Low.AtCall v k root 0x205970 ret sp (Roles.procAddr who) 0x629980 buf (num n))
    (_low : ret.toNat < 2^32) (_room : Space (v.state k).cpu.external sp 11)
    (_ctx : Irq.Low.Transfer.HybridCopy.Context v k root who buf n false pa)
    (_area : Pipes.Area (v.state k).cpu.external pipe) (_pos : 0 < n) (_cap : n ≤ chunkMax),
    IrqCopy v.real (v.cut k) (v.cut (k+copyCost buf n)) root ret sp (Transfer.HybridCopy.bytes pa) Pipes.scratch n
  toUser : ∀ {k n : Nat} {sp ret root pa buf : Word} {who : Fin 16} {pipe : Harness.Pipe}
    (_a : Irq.Low.AtCall v k root 0x205b90 ret sp (Roles.procAddr who) buf 0x629980 (num n))
    (_low : ret.toNat < 2^32) (_room : Space (v.state k).cpu.external sp 11)
    (_ctx : Irq.Low.Transfer.HybridCopy.Context v k root who buf n true pa)
    (_area : Pipes.Area (v.state k).cpu.external pipe) (_pos : 0 < n) (_cap : n ≤ chunkMax),
    IrqCopy v.real (v.cut k) (v.cut (k+copyCost buf n)) root ret sp Pipes.scratch (Transfer.HybridCopy.bytes pa) n
  string : ∀ {k n : Nat} {sp ret root pa buf dst : Word} {who : Fin 16}
    (_a : Irq.Low.AtCall v k root 0x205db0 ret sp (Roles.procAddr who) dst buf (num n))
    (_low : ret.toNat < 2^32) (_room : Space (v.state k).cpu.external sp 9)
    (_ctx : Irq.Low.Transfer.HybridCopy.Context v k root who buf n false pa)
    (_dest : CharBuffer (v.state k).cpu.external dst n),
    ∃ l count, count ≤ n ∧
      IrqSyscallResult v.real (v.cut k) (v.cut l) root ret sp (irqReg v.real (v.cut l) 0)
        (StrMask sp dst count) ∧
      StringOutcome (M v.real (v.cut k)) (M v.real (v.cut l)) pa dst n count
        (irqReg v.real (v.cut l) 0)
  crossFrom : ∀ {k n : Nat} {sp ret root buf : Word} {who : Fin 16} {pipe : Harness.Pipe}
    (_c : Irq.Low.Transfer.HybridCopy.Crossing v k root who buf n)
    (_a : Irq.Low.AtCall v k root 0x205970 ret sp (Roles.procAddr who) 0x629980 buf (num n))
    (_low : ret.toNat < 2^32) (_room : Space (v.state k).cpu.external sp 11)
    (_area : Pipes.Area (v.state k).cpu.external pipe),
    IrqCopy v.real (v.cut k) (v.cut (k+(295+5*n))) root ret sp
      (Transfer.HybridCopy.bytes (Transfer.HybridCopy.physical who buf.toNat)) Pipes.scratch n
  crossTo : ∀ {k n : Nat} {sp ret root buf : Word} {who : Fin 16} {pipe : Harness.Pipe}
    (_c : Irq.Low.Transfer.HybridCopy.Crossing v k root who buf n)
    (_a : Irq.Low.AtCall v k root 0x205b90 ret sp (Roles.procAddr who) buf 0x629980 (num n))
    (_low : ret.toNat < 2^32) (_room : Space (v.state k).cpu.external sp 11)
    (_area : Pipes.Area (v.state k).cpu.external pipe),
    IrqCopy v.real (v.cut k) (v.cut (k+(295+5*n))) root ret sp
      Pipes.scratch (Transfer.HybridCopy.bytes (Transfer.HybridCopy.physical who buf.toNat)) n
  crossString : ∀ {k n : Nat} {sp ret root buf dst : Word} {who : Fin 16}
    (_c : Irq.Low.Transfer.HybridCopy.Crossing v k root who buf n)
    (_a : Irq.Low.AtCall v k root 0x205db0 ret sp (Roles.procAddr who) dst buf (num n))
    (_low : ret.toNat < 2^32) (_room : Space (v.state k).cpu.external sp 9)
    (_dest : CharBuffer (v.state k).cpu.external dst n)
    (_firstNZ : ∀ j < cut buf,
      memLoad (M v.real (v.cut k)) (Transfer.HybridCopy.bytes (Transfer.HybridCopy.physical who buf.toNat) j) 8 ≠ 0),
    ∃ l count, cut buf < count ∧ count ≤ n ∧
      IrqSyscallResult v.real (v.cut k) (v.cut l) root ret sp (irqReg v.real (v.cut l) 0)
        (StrMask sp dst count) ∧
      StringOutcome (M v.real (v.cut k)) (M v.real (v.cut l))
        (Transfer.HybridCopy.physical who buf.toNat) dst n count (irqReg v.real (v.cut l) 0)

section Files
open Low.Ramfs
open _root_.JobChannel.Harness.Workspace (fragment applyEdit)
structure ScheduledFiles (v : Irq.View) : Prop where
  read : ∀ {k : Nat} {ret root pa buf asked : Word} {slot : Fin 16} {d : Harness.Pipe} {idx : Fin 128} {fd : Fin 32} {i : Ramfs.Slot}
    (_a : Irq.Low.Ramfs.FileEntry v k root ret false 12 slot fd idx buf asked)
    (_ok : flagsWord (v.state k).cpu.external idx &&& 3 ≠ 1)
    (_which : ofileIdx (v.state k).cpu.external idx = BitVec.ofNat 32 i.val)
    (_ctx : Irq.Low.Transfer.HybridCopy.Context v k root slot buf (amount asked) true pa)
    (_area : Pipes.Area (v.state k).cpu.external d)
    (_res : Ramfs.Resident (v.state k).cpu.external)
    (_pages : ReadPool (M v.real (v.cut k))) (_inv : RamfsInvariants (M v.real (v.cut k))),
    let m := M v.real (v.cut k)
    let n := requestedRead m idx i (amount asked)
    ∃ l, IrqFileReturn v.real (v.cut k) (v.cut l) root ret (num n) ∧
      filePosition (M v.real (v.cut l)) idx = filePosition m idx + num n ∧
      buffer (M v.real (v.cut l)) (Transfer.HybridCopy.bytes pa) n =
        ((inodeBytes m i).drop (filePosition m idx).toNat).take (amount asked)
  write : ∀ {k : Nat} {ret root pa buf asked : Word} {slot : Fin 16} {d : Harness.Pipe} {idx : Fin 128} {fd : Fin 32} {i : Ramfs.Slot}
    (_a : Irq.Low.Ramfs.FileEntry v k root ret true 18 slot fd idx buf asked)
    (_ok : flagsByte (v.state k).cpu.external idx &&& 3 ≠ 0)
    (_which : ofileIdx (v.state k).cpu.external idx = BitVec.ofNat 32 i.val)
    (_ctx : Irq.Low.Transfer.HybridCopy.Context v k root slot buf (amount asked) false pa)
    (_area : Pipes.Area (v.state k).cpu.external d)
    (_res : Ramfs.Resident (v.state k).cpu.external) (_pos : 0 < amount asked)
    (_spec : CanWrite (v.state k).cpu.external i
      (writePosition (v.state k).cpu.external idx i).toNat (amount asked))
    (files : Harness.Workspace.Store) (id : Harness.Workspace.Inode)
    (_same : files id = inodeBytes (M v.real (v.cut k)) i),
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
      ∀ j, j ≠ i → inodeBytes (M v.real (v.cut l)) j = inodeBytes m j

end Files
end JobChannel.HTTPS.Agent.Release

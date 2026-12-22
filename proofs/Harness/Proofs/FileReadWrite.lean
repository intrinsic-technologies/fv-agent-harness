import Harness.Proofs.FileExecution
import Harness.Proofs.CopyFault

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop Channel
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart)

namespace Ramfs
open _root_.JobChannel.HTTPS.Agent.Low.Transfer (InvalidUserSpan copyFaultCost uaccessFaultCost)
variable {r : KernelRun} {k : Nat} {root ret sp buf asked : Word}
  {slot : Fin 16} {fd : Fin 32} {idx : Fin 128} {i : Slot}

theorem sys_write_efault (o : Ordinary r)
    (s : FileEntry r k root ret true 12 slot fd idx buf asked)
    (ok : flagsByte (r.state k).cpu.external idx &&& 3 ≠ 0) (pos : 0 < amount asked)
    (bad : InvalidUserSpan (r.state k).cpu.external slot buf (amount asked) false) :
    let cost := copyFaultCost (r.state k).cpu.external slot buf (amount asked) false
    FileReturn r k (k+30+cost+4+4) root ret 0xfffffffffffffff2 := by
  have a := fileWriteCall (depth := 11) o s ok
  obtain ⟨bk,ax,fl⟩ := Transfer.copyFromUserFault o (n := amount asked) a.seen (by decide)
    a.room pos (amount_bound asked) (bad.keep pos a.over.frame a.high.ram)
  dsimp only
  rw [← Transfer.copyFaultCost_eq pos a.high.ram]
  exact faultReturn o a bk ax fl

theorem sys_read_efault (o : Ordinary r)
    (s : FileEntry r k root ret false 2 slot fd idx buf asked)
    (ok : flagsWord (r.state k).cpu.external idx &&& 3 ≠ 1) (pos : 0 < amount asked)
    (bad : InvalidUserSpan (r.state k).cpu.external slot buf (amount asked) true) :
    let cost := uaccessFaultCost (r.state k).cpu.external slot buf (amount asked) true
    FileReturn r k (k+38+cost+4+8) root ret 0xfffffffffffffff2 := by
  have a := fileReadCall (depth := 1) o s ok
  obtain ⟨bk,ax,fl⟩ := Transfer.uaccessOkFault (write := true) (n := amount asked) o
    a.seen (by decide) a.room.fst pos (amount_bound asked) (bad.keep pos a.over.frame a.high.ram)
  dsimp only
  rw [← Transfer.uaccessFaultCost_eq pos a.high.ram]
  exact faultReturn o a bk ax fl

theorem sys_fstat_copy_fault (o : Ordinary r) (h : Reached r k root 0x202c9b)
    (proc : reg (stage r k) 7 = Roles.procAddr slot)
    (buf0 : reg (stage r k) 3 = buf) (rsp : reg (stage r k) 4 = sp)
    (room : Space (r.state k).cpu.external sp 12)
    (bad : Transfer.InvalidUserSpan (r.state k).cpu.external slot buf 32 true) :
    let l := k+4+Transfer.copyFaultCost (r.state k).cpu.external slot buf 32 true
    Reached r l root 0x202cac ∧ reg (stage r l) 0 = 0xfffffffffffffff2 ∧
    reg (stage r l) 4 = sp ∧ Flow r k l (StackPart sp) ∧
    (∀ j, j=12 ∨ j=13 → reg (stage r l) j = reg (stage r k) j) := by
  have a : Changed r k root 0x202c9f 2 (reg (stage r k) 5 + (0xc8#8).signExtend 64) :=
    lea64Step o h 0x48 (by decide) 2 (.base 5 (.d8 0xc8)) (by decide) rfl rfl
      (by constructor; decide; decide; kernel_rfl)
  have b : Changed r (k+1) root 0x202ca4 1 32 :=
    mov32Imm32Step o a.dest 0xb9 (by unfold MovImmOpcode; decide) 32
      (by constructor; decide; decide; kernel_rfl)
  have c : Changed r (k+2) root 0x202ca7 6 (reg (stage r (k+2)) 3) :=
    mov64RRStep o b.dest 0x48 0xde (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have before := (a.still.trans b.still).trans c.still
  have space := room.move (mem':=(r.state (k+3)).cpu.external) (fun _ x => x.transport before.frame)
  have call0 : Pushed r (k+3) root 0x205b90 (sp-8) 0x202cac :=
    call o c.dest (by rw [c.other 4 (by decide),b.other 4 (by decide),a.other 4 (by decide),rsp])
      space.fst 0x2ee4 (by constructor; decide; decide; kernel_rfl) (by decide)
  have seen : AtCall r (k+4) root 0x205b90 0x202cac (sp-8) (Roles.procAddr slot)
      buf (reg (stage r k) 5 + (0xc8#8).signExtend 64) (num 32) := by
    refine ⟨call0.dest,call0.ptr,call0.keep call0.entry,call0.top,?_,?_,?_,?_⟩
    · rw [call0.regs 7 (by decide),c.other 7 (by decide),b.other 7 (by decide),a.other 7 (by decide),proc]
    · rw [call0.regs 6 (by decide),c.val,b.other 3 (by decide),a.other 3 (by decide),buf0]
    · rw [call0.regs 2 (by decide),c.other 2 (by decide),b.other 2 (by decide),a.val]
    · rw [call0.regs 1 (by decide),c.other 1 (by decide),b.val]; rfl
  have high := call0.high.trans before.high
  have over := (Pipes.Over.plain before).trans call0.over
  obtain ⟨back,ax,flow⟩ := Transfer.copyToUserFault (n:=32) o seen (by decide)
    (space.rest.move (fun _ x => call0.keep x)) (by decide) (by decide)
    (bad.keep (by decide) over.frame high.ram)
  have top := sub8Bound space.fst
  dsimp only
  rw [← Transfer.copyFaultCost_eq (by decide : 0 < 32) high.ram]
  refine ⟨back.dest,ax,back.ptr.trans (BitVec.sub_add_cancel _ _),
    ((Flow.plain before).trans (.push call0 top)).trans
      (flow.allow fun _ hx => ⟨hx.1,by have := hx.2; omega⟩),?_⟩
  intro q hq
  rcases hq with rfl|rfl <;> rw [back.keep _ (by decide) (by decide),call0.regs _ (by decide),
    c.other _ (by decide),b.other _ (by decide),a.other _ (by decide)]

theorem sys_fstat_efault (o : Ordinary r) (a : Entering r k root 0x202c00 ret 21)
    (tables : LiveTables (r.state k).cpu.external) (live : Resident (r.state k).cpu.external)
    (handle : fdOfile (r.state k).cpu.external slot fd = idx.val+1)
    (proc : reg (stage r k) 7 = Roles.procAddr slot) (arg : reg (stage r k) 6 = num fd.val)
    (dest : reg (stage r k) 2 = buf) (kind : StatSource (r.state k).cpu.external idx i)
    (bad : Transfer.InvalidUserSpan (r.state k).cpu.external slot buf 32 true) :
    ∃ t, SyscallResult r k t root ret (reg (stage r k) 4) 0xfffffffffffffff2
      (StackPart (reg (stage r k) 4)) := by
  obtain ⟨l,s⟩ := sys_fstat_build o a tables live handle proc arg dest kind
  obtain ⟨room,hi,loc,_⟩ := s.saved.space
  have top := a.stack.words.first.hi
  have high := Transfer.stackHigh s.full (by omega)
  obtain ⟨pc,ax,ptr,fl,regs⟩ := sys_fstat_copy_fault o s.pc s.proc s.arg s.ptr
    (flowSpace s.flow room) (bad.keep (by decide) (Transfer.stackStatic s.full).frame high.ram)
  obtain ⟨ret0,_⟩ := s.saved.finish (P:=fun _ => False) o pc ptr
    (fun j hj => (regs j hj).trans (s.upper j hj))
    ((s.flow.trans (fl.allow fun _ h => ⟨h.1,by have := h.2; omega⟩)).allow fun _ h => .inl h)
    (fun _ h => h.elim)
  exact ⟨_,ret0.dest,ret0.rsp,ret0.rax.trans ax,ret0.callee,ret0.flow.allow fun _ h => h.resolve_right id⟩

end Ramfs
end JobChannel.HTTPS.Agent.Low

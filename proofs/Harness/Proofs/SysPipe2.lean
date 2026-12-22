import Harness.Proofs.PipeFault
import Harness.Proofs.Pipe2Install

set_option autoImplicit false
set_option maxHeartbeats 2400000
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
open Channel
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open _root_.JobChannel.HTTPS.Agent.Low.Dispatch (cmp64Imm8Step cmpMem64Step load32LowStep store32ImmStep)
open _root_.JobChannel.HTTPS.Agent.Low.Trap (mov64Imm32Step)
open _root_.JobChannel.HTTPS.Agent.Pipes (small_add Stationary)

variable {root ret sp p q : Word} {r : KernelRun} {k l : Nat} {P : Word → Prop}

open IoBytes
open Startup Startup.Window
open Transfer (InvalidUserSpan homeOf)
variable {who : Fin 16} {buf : Word} {entry : Nat}

theorem sysPipe2_efault (o : Ordinary r) (a : Entering r k root 0x202cc0 ret 6)
    (ok : pipeFlagsOK (reg (stage r k) 2))
    (di : reg (stage r k) 7 = Roles.procAddr who) (si : reg (stage r k) 6 = buf)
    (room : Space (r.state k).cpu.external (pipeSp r k) 2)
    (bad : InvalidUserSpan (r.state k).cpu.external who buf 8 true) :
    ∃ l, SyscallResult r k l root ret (reg (stage r k) 4) 0xfffffffffffffff2 (StackPart (reg (stage r k) 4)) := by
  have f := sysPipe2_to_probe o a ok di si room
  have hi := a.stack.words.first.hi
  obtain ⟨back,err,fl⟩ := Transfer.uaccessOkFault o (write := true) f.arg (by decide)
    f.space (by decide) (by decide) (ioBad bad (by decide) f.flow (by omega))
  let j := k+17+Transfer.uaccessFaultCost (r.state (k+17)).cpu.external who buf 8 true
  have s0 : Changed r j root 0x202cfd 1 (reg (stage r j) 0) :=
    mov64RRStep o back.dest 0x48 0xc1 (by decide) rfl b202cfa
  have s1 : Changed r (j+1) root 0x202d04 0 0xfffffffffffffff2 :=
    mov64Imm32Step o s0.dest 0x48 0xc0 (by decide) rfl rfl 0xfffffff2 b202cfd
  obtain ⟨s2,z,_⟩ := test64SelfStep o s1.dest 0x48 0xc9 (by decide) rfl rfl b202d04
  have nz : cc (stage r (j+3)) 4 = false := by
    rw [z]
    change decide (reg (stage r (j+2)) 1 = 0) = false
    rw [s1.other 1 (by decide),s0.val,err]
    decide
  have s3 := cond8 o s2.dest 4 15 false nz b202d07 (by decide)
  have tail : Still r j (j+4) := ((s0.still.trans s1.still).trans s2.still).trans s3.still
  have pos := back.ptr
  rw [BitVec.sub_add_cancel] at pos
  have le : (pipeSp r k - 8).toNat ≤ (reg (stage r k) 4 - 48).toNat := by
    have lo := f.frame.first.lo
    have bd := sub8Bound room.fst
    have sub : (pipeSp r k).toNat ≤ (reg (stage r k) 4 - 48).toNat := by
      unfold pipeSp
      rw [BitVec.toNat_sub, show (24 : Word).toNat = 24 from rfl]
      omega
    omega
  have le' : (reg (stage r k) 4 - 48).toNat ≤ (reg (stage r k) 4).toNat := by
    have lo := a.stack.words.first.lo
    rw [BitVec.toNat_sub, show (48 : Word).toNat = 48 from rfl]
    omega
  have mid := (ioWiden fl le).trans (.plain tail)
  refine ⟨_,sysPipe2_return o s3.dest ?_ (ioWords f.frame mid) a.low ?_ (f.flow.trans (ioWiden mid le'))⟩
  · rw [s3.regs,s2.regs,s1.other 4 (by decide),s0.other 4 (by decide),pos]
  · rw [s3.regs,s2.regs,s1.val]

def Pipe2Safe (r : KernelRun) (k l : Nat) (root ret buf : Word) (who : Fin 16) : Prop :=
  ConfinedFds (r.state l).cpu.external ∧ ExistingFds (r.state k).cpu.external (r.state l).cpu.external ∧
  ((∃ err, (err = 0xffffffffffffffea ∨ err = 0xfffffffffffffff2 ∨ err = 0xffffffffffffffe8) ∧
    SyscallResult r k l root ret (reg (stage r k) 4) err (StackPart (reg (stage r k) 4))) ∨
   (∃ slot a b rd wr, Pipe2Success r k l root ret buf who slot a b rd wr ∧
     8 ≤ rd.val ∧ 8 ≤ wr.val ∧ 4 ≤ slot.val))

private theorem pipe2Failure {err : Word} (conf : ConfinedFds (r.state k).cpu.external)
    (errno : err = 0xffffffffffffffea ∨ err = 0xfffffffffffffff2 ∨ err = 0xffffffffffffffe8)
    (res : SyscallResult r k l root ret (reg (stage r k) 4) err (StackPart (reg (stage r k) 4))) :
    Pipe2Safe r k l root ret buf who := by
  have same := fdReadPreserved_stack res.flow
  refine ⟨?_,fun s j _ => same s j,.inl ⟨err,errno,res⟩⟩
  intro s j d w hit
  rw [(same s j).1] at hit; rw [(same s j).2]; exact conf s j d w hit

theorem sysPipe2_preserves_confinedFds (o : Ordinary r) (start : Entering r k root 0x202cc0 ret 6)
    (proc : reg (stage r k) 7 = Roles.procAddr who) (ptr : reg (stage r k) 6 = buf)
    (area : StackCopy.LocalBuffer (r.state k).cpu.external (pipeArray r k) 16)
    (room : Space (r.state k).cpu.external (pipeSp r k) 12)
    (tables : LiveTables (r.state k).cpu.external) (reserved : BootReserved (r.state k).cpu.external)
    (conf : ConfinedFds (r.state k).cpu.external)
    (memory : InvalidUserSpan (r.state k).cpu.external who buf 8 true ∨
      ∃ live, Transfer.CopyContext r k root who live buf 8) :
    ∃ l, Pipe2Safe r k l root ret buf who := by
  by_cases ok : pipeFlagsOK (reg (stage r k) 2)
  · rcases memory with bad|⟨live,ctx⟩
    · obtain ⟨l,res⟩ := sysPipe2_efault o start ok proc ptr ⟨room.fst,room.rest.fst,True.intro⟩ bad
      exact ⟨l,pipe2Failure conf (.inr (.inl rfl)) res⟩
    · have mid : Space (r.state k).cpu.external (pipeSp r k) 5 :=
        ⟨room.fst,room.rest.fst,room.rest.rest.fst,room.rest.rest.rest.fst,room.rest.rest.rest.rest.fst,True.intro⟩
      have noSpace (h : (¬ TwoFds (r.state k).cpu.external who ∨ freeCount (r.state k).cpu.external 128 < 2) ∨
          ∀ i : Fin 16, pipeUsed (r.state k).cpu.external i ≠ 0) : ∃ l, Pipe2Safe r k l root ret buf who := by
        obtain ⟨l,res⟩ := sysPipe2_exhausted o start ok proc ptr mid ctx.words.toRow ctx.sparse ctx.span tables h
        exact ⟨l,pipe2Failure conf (.inr (.inr rfl)) res⟩
      by_cases fds : TwoFds (r.state k).cpu.external who
      · by_cases few : freeCount (r.state k).cpu.external 128 < 2
        · exact noSpace (.inl (.inr few))
        · by_cases openPipe : ∃ i : Fin 16, pipeUsed (r.state k).cpu.external i = 0
          · obtain ⟨l,slot,a,b,rd,wr,h⟩ := sysPipe2_success o start ok proc ptr ctx area room tables fds
              (Nat.le_of_not_gt few) openPipe
            obtain ⟨dr,dw,ds,cf⟩ := h.confined reserved conf
            exact ⟨l,cf,h.existing,.inr ⟨slot,a,b,rd,wr,h,dr,dw,ds⟩⟩
          · exact noSpace (.inr (fun i eq => openPipe ⟨i,eq⟩))
      · exact noSpace (.inl (.inl fds))
  · have res := sysPipe2_einval o start.dest start.stack.words.first start.low ok
    exact ⟨_,pipe2Failure conf (.inl rfl)
      ⟨res.dest,res.rsp,res.rax,res.callee,res.flow.allow (fun _ h => False.elim h)⟩⟩

end JobChannel.HTTPS.Agent.Low

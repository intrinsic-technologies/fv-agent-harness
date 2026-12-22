import Harness.Proofs.PipeFault
import Harness.Proofs.IovLoop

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
open Transfer (InvalidUserSpan)
variable {who : Fin 16} {buf : Word} {entry n : Nat}

theorem sysReadv_efault (o : Ordinary r) (a : Entering r k root 0x2028c0 ret 7)
    (di : reg (stage r k) 7 = Roles.procAddr who) (dx : reg (stage r k) 2 = buf)
    (cnt : reg (stage r k) 1 = num n) (pos : 0 < n) (cap : n ≤ 16)
    (room : Space (r.state k).cpu.external (iovSp r k) 12)
    (bad : InvalidUserSpan (r.state k).cpu.external who buf (n*16) false) :
    ∃ l, SyscallResult r k l root ret (reg (stage r k) 4) 0xfffffffffffffff2 (StackPart (reg (stage r k) 4)) := by
  have f := sysReadv_to_copy o a di dx cnt cap room
  have hi := a.stack.words.first.hi
  obtain ⟨back,err,fl⟩ := Transfer.copyFromUserFault o f.arg (by decide) f.space
    (by omega) (by unfold Harness.chunkMax; omega) (ioBad bad (by omega) f.flow (by omega))
  let j := k+17+Transfer.copyFaultCost (r.state (k+17)).cpu.external who buf (n*16) false
  have s0 : Changed r j root 0x202906 12 0xfffffffffffffff2 :=
    mov64Imm32Step o back.dest 0x49 0xc4 (by decide) rfl rfl 0xfffffff2 b2028ff
  obtain ⟨s1,z,_⟩ := test64SelfStep o s0.dest 0x48 0xc0 (by decide) rfl rfl b202906
  have nz : cc (stage r (j+2)) 5 = true := by
    rw [cc,condHolds_5,←condHolds_4,←cc,z]
    change (!(decide (reg (stage r (j+1)) 0 = 0))) = true
    rw [s0.other 0 (by decide),err]
    decide
  have s2 := cond32 o s1.dest 5 0x90 true nz b202909 (by decide)
  have tail : Still r j (j+3) := (s0.still.trans s1.still).trans s2.still
  have p := back.ptr
  rw [BitVec.sub_add_cancel] at p
  obtain ⟨l0,l1,l2⟩ := iovLe a
  have mid := (ioWiden fl (Nat.le_trans (sub8_le room.fst l0) l1)).trans (.plain tail)
  refine ⟨_,sysReadv_return o s2.dest ?_ (ioWords f.image mid) a.low ?_ (f.flow.trans (ioWiden mid l2))⟩
  · rw [s2.regs,s1.regs,s0.other 4 (by decide),p]
  · rw [s2.regs,s1.regs,s0.val]

theorem sysWritev_efault (o : Ordinary r) (a : Entering r k root 0x2029c0 ret 7)
    (di : reg (stage r k) 7 = Roles.procAddr who) (dx : reg (stage r k) 2 = buf)
    (cnt : reg (stage r k) 1 = num n) (pos : 0 < n) (cap : n ≤ 16)
    (room : Space (r.state k).cpu.external (iovSp r k) 12)
    (bad : InvalidUserSpan (r.state k).cpu.external who buf (n*16) false) :
    ∃ l, SyscallResult r k l root ret (reg (stage r k) 4) 0xfffffffffffffff2 (StackPart (reg (stage r k) 4)) := by
  have f := sysWritev_to_copy o a di dx cnt cap room
  have hi := a.stack.words.first.hi
  obtain ⟨back,err,fl⟩ := Transfer.copyFromUserFault o f.arg (by decide) f.space
    (by omega) (by unfold Harness.chunkMax; omega) (ioBad bad (by omega) f.flow (by omega))
  let j := k+17+Transfer.copyFaultCost (r.state (k+17)).cpu.external who buf (n*16) false
  have s0 : Changed r j root 0x202a06 12 0xfffffffffffffff2 :=
    mov64Imm32Step o back.dest 0x49 0xc4 (by decide) rfl rfl 0xfffffff2 b2029ff
  obtain ⟨s1,z,_⟩ := test64SelfStep o s0.dest 0x48 0xc0 (by decide) rfl rfl b202a06
  have nz : cc (stage r (j+2)) 5 = true := by
    rw [cc,condHolds_5,←condHolds_4,←cc,z]
    change (!(decide (reg (stage r (j+1)) 0 = 0))) = true
    rw [s0.other 0 (by decide),err]
    decide
  have s2 := cond32 o s1.dest 5 0x90 true nz b202a09 (by decide)
  have tail : Still r j (j+3) := (s0.still.trans s1.still).trans s2.still
  have p := back.ptr
  rw [BitVec.sub_add_cancel] at p
  obtain ⟨l0,l1,l2⟩ := iovLe a
  have mid := (ioWiden fl (Nat.le_trans (sub8_le room.fst l0) l1)).trans (.plain tail)
  refine ⟨_,sysWritev_return o s2.dest ?_ (ioWords f.image mid) a.low ?_ (f.flow.trans (ioWiden mid l2))⟩
  · rw [s2.regs,s1.regs,s0.other 4 (by decide),p]
  · rw [s2.regs,s1.regs,s0.val]

open Startup Startup.Window
variable {d : Harness.Pipe} {wr : Bool} {asked ans : Word} {t u len : Nat}
variable {evt : Pipes.Transfer} {live : Present}

theorem sysIoStep_fault
    (h : Syscall r (k+n) root (iovRA wr) d wr buf asked) (o : Ordinary r)
    (w : Pipes.Window r k n d) (route : decision r (k+n) d wr asked = .copy len)
    (bad : InvalidUserSpan (r.state (k+n)).cpu.external (Pipes.actor d wr) buf len (!wr)) :
    ∃ t u, SysIoStep r k n t u root d wr buf asked 0xfffffffffffffff2 .idle ∧
      Pipes.Waits r k n u ∧ Flow r (k+n) (k+u) (StackPart (reg (stage r (k+n)) 4)) := by
  cases wr with
  | false =>
    obtain ⟨_,_,recp,gap,_,fl⟩ := Dispatch.sysReadFault h o w route bad
    exact ⟨_,_,⟨h,recp⟩,gap,fl⟩
  | true =>
    obtain ⟨_,_,recp,gap,_,fl⟩ := Dispatch.sysWriteFault h o w route bad
    exact ⟨_,_,⟨h,recp⟩,gap,fl⟩

def IovAccess (r : KernelRun) (k : Nat) (root : Word) (d : Harness.Pipe) (wr : Bool)
    (buf : Word) (n : Nat) : Prop :=
  ∀ i < n, ∀ m len,
    let base := iovWord r k (Pipes.actor d wr) buf (16*i)
    let asked := iovWord r k (Pipes.actor d wr) buf (16*i+8)
    Syscall r (k+m) root (iovRA wr) d wr base asked →
    Pipes.Window r k m d → decision r (k+m) d wr asked = .copy len →
    InvalidUserSpan (r.state (k+m)).cpu.external (Pipes.actor d wr) base len (!wr) ∨
    ∃ live, Transfer.CopyContext r (k+m) root (Pipes.actor d wr) live base len

private theorem iovBytes (ctx : Transfer.CopyContext r k root who live buf len) :
    ∃ data : List UInt8, len = data.length ∧
    Pipes.HoldsBytes (r.state k).cpu.external (Transfer.userAt (Transfer.homeOf who) buf) data := by
  let f := fun i : Fin len => ((r.state k).cpu.external[Transfer.userByte who buf i.val]?).getD 0
  refine ⟨List.ofFn f,by rw [List.length_ofFn],?_⟩
  intro i hi
  have lt : i < len := by simpa only [List.length_ofFn] using hi
  refine ⟨(Transfer.userByte_bounds who ctx.span lt).1,?_⟩
  rw [List.getElem_ofFn]
  change (r.state k).cpu.external[Transfer.userByte who buf i]? =
    some (((r.state k).cpu.external[Transfer.userByte who buf i]?).getD 0)
  have present := ctx.resident i lt
  cases eq : (r.state k).cpu.external[Transfer.userByte who buf i]? with
  | none => rw [eq] at present; contradiction
  | some x => rfl

theorem sysIoCallback_of_access (o : Ordinary r) (access : IovAccess r k root d wr buf n) :
    SysIoCallback r k root d wr buf n := by
  intro i hi m h win
  let base := iovWord r k (Pipes.actor d wr) buf (16*i)
  let ask := iovWord r k (Pipes.actor d wr) buf (16*i+8)
  cases route : decision r (k+m) d wr ask with
  | stop ticks word =>
    refine ⟨_,_,_,_,sysIoStep_stop h o win route,?_⟩
    rw [←Nat.add_assoc]
    exact (sysIoStep_stopFlow h o win.area win.bound route).allow fun _ => Or.inl
  | copy len =>
    rcases access i hi m len h win route with bad | ⟨live,ctx⟩
    · obtain ⟨_,_,step,_,fl⟩ := sysIoStep_fault h o win route bad
      exact ⟨_,_,_,_,step,fl.allow fun _ => Or.inl⟩
    cases wr with
    | false =>
      obtain ⟨_,_,_,cert⟩ := Transfer.readComplete h o win route ctx
      have flow := Dispatch.readCompleteFlow h o win route ctx
      refine ⟨_,_,_,_,⟨h,cert⟩,flow.allow ?_⟩
      rintro x (st | rg | ⟨j,lt,rfl⟩)
      · exact .inl st
      · exact .inr (.inl rg)
      · exact .inr (.inr (Transfer.userByte_bounds _ ctx.span lt).1)
    | true =>
      obtain ⟨data,eq,src⟩ := iovBytes ctx
      subst len
      obtain ⟨_,_,cert⟩ := Transfer.writeComplete h o win route ctx.map ctx.words ctx.sparse ctx.span src
      have flow := Dispatch.writeCompleteFlow h o win route ctx.map ctx.words ctx.sparse ctx.span src
      exact ⟨_,_,_,_,⟨h,cert⟩,flow.allow fun _ hit => hit.imp_right Or.inl⟩

theorem sysRwv (o : Ordinary r) (a : Entering r k root (iovEntry wr) ret 7)
    (di : reg (stage r k) 7 = Pipes.process d wr)
    (si : reg (stage r k) 6 = num (Pipes.fd d wr).val) (dx : reg (stage r k) 2 = buf)
    (cnt : reg (stage r k) 1 = num n) (pos : 0 < n) (cap : n ≤ 16)
    (room : Space (r.state k).cpu.external (iovSp r k) (12+pushes wr+1))
    (ctx : Transfer.CopyContext r k root (Pipes.actor d wr) live buf (n*16))
    (area : StackCopy.LocalBuffer (r.state k).cpu.external (iovSp r k) (n*16))
    (wire : Mapped (r.state k).cpu.external d wr) (win : Pipes.Window r k 0 d)
    (access : IovAccess r k root d wr buf n) :
    ∃ u v log, SyscallResult r k (k+u) root ret (reg (stage r k) 4) v (IovWrites (reg (stage r k) 4) d) ∧
      IovRun r k root d wr 0 (iovItems r k (Pipes.actor d wr) buf 0 n) 0 u v log ∧
      IovExact r k 0 u log ∧ log.length ≤ n := by
  have handler := sysIoCallback_of_access o access
  obtain ⟨l,cur,fl⟩ := sysRwv_start o a di dx cnt pos cap (room.limit (by omega)) ctx area
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le fl.order
  have fw : Flow r (k+0) (k+j) (Dispatch.DispatchMask (reg (stage r k) 4) (Pipes.actor d wr)) :=
    fl.allow fun _ => Or.inl
  cases n with
  | zero => omega
  | succ m =>
    obtain ⟨u,v,log,res,run⟩ := iovLoop (m := m) o a si room wire handler (by omega) cur
      (Dispatch.flowWindow fw win) (fl.allow fun _ => Or.inl)
    have all := iovWithGap (Dispatch.flowWaits fw win.frames) run
    obtain ⟨exactLog,le⟩ := sysRwv_journal o all
    have length (count i : Nat) : (iovItems r k (Pipes.actor d wr) buf i count).length = count := by
      induction count generalizing i with
      | zero => rfl
      | succ m ih => rw [iovItems,List.length_cons,ih]
    rw [length] at le
    exact ⟨u,v,log,res,all,exactLog,le⟩

end JobChannel.HTTPS.Agent.Low

import Harness.Proofs.UaccessFault
import Harness.Proofs.CopyProcedure

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
variable {s t : Cpu} {root a x : BitVec 64} {m : Uart.Bus} {n : Nat}
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
variable {p q : Word} {r : KernelRun} {bs : List UInt8} {i : Nat}
open Device
variable {k : Nat} {v : BitVec n} {bus : Device.Bus}

open X86Proofs.VM Loop
namespace Transfer
open Startup Startup.Window
variable {u l j pos : Nat} {mem mem' : Ram} {buf hub high : Word}
variable {who : Fin 16} {d : Bool} {ret sp : Word}
open _root_.JobChannel.Harness (chunkMax)
open Pipes (Over Static Above FromReturn ToReturn Stays)
open JobChannel.HTTPS.Agent.Low.Direct (atOffset atLoop Flow StackPart)

private theorem faultReturn (o : Ordinary r) (a : CopyBody r k l ret sp d buf hub n)
    (pc : Reached r l root (atLoop d 0x205a5f))
    (status : Contains (r.state l).cpu.external (sp+16) 0xfffffffffffffff2)
    (stack : Stack r k 11 [ret]) (low : ret.toNat < 2^32) :
    Pipes.Back r k (l+9) root ret (reg (stage r k) 4) ∧
    reg (stage r (l+9)) 0 = 0xfffffffffffffff2 ∧
    Flow r k (l+9) (StackPart (reg (stage r k) 4)) := by
  have done := returnStatus (ans := 0xfffffffffffffff2) (entry := k) o pc (a.ptr.trans a.pos)
    (by rw [a.ptr,a.bp]) (by rw [a.ptr]; exact status) (by rw [a.ptr]; exact a.stack) low
  have flow := a.flow.trans (.plain done.steps)
  refine ⟨⟨done.dest,done.ptr,done.saved,?_⟩,done.answer,flow⟩
  intro x ge hi
  rw [stepUp stack.words.first.toCell] at ge
  exact flow.frame x (.inl hi) (by unfold StackPart; omega)

theorem copyProcedureFault (o : Ordinary r)
    (a : AtCall r k root (atOffset d 0x205970) ret sp (Roles.procAddr who)
      (if d then buf else hub) (if d then hub else buf) (num n))
    (low : ret.toNat < 2 ^ 32) (room : Space (r.state k).cpu.external sp 11)
    (pos : 0 < n) (cap : n ≤ chunkMax)
    (bad : InvalidUserSpan (r.state k).cpu.external who buf n d) :
    let l := k + copyFaultCost (r.state k).cpu.external who buf n d
    Pipes.Back r k l root ret sp ∧
    reg (stage r l) 0 = 0xfffffffffffffff2 ∧
    Flow r k l (StackPart sp) := by
  have stack : Stack r k 11 [ret] := Stack.start (by rw [a.ptr]; exact room)
    (by rw [a.ptr]; exact ⟨a.cell,a.top⟩)
  obtain ⟨start,dest,proc⟩ := copyStart (d := d) (ret := ret) (buf := buf) (hub := hub)
    o ⟨a.dest,stack,low⟩ a.process a.toPtr a.fromPtr a.count cap
  rw [ite_eq_right (Nat.ne_of_gt pos)] at dest
  obtain ⟨body,status,test,proc,stop⟩ := copyAlign o start dest proc cap
  dsimp only
  rw [←a.ptr,copyFaultCost]
  by_cases ovf : 2^64 ≤ buf.toNat+n
  · rw [ite_eq_left ovf] at test ⊢
    exact faultReturn o body test status stack low
  rw [ite_eq_right ovf] at test ⊢
  have nw := Nat.lt_of_not_ge ovf
  obtain ⟨checked,saved,pc,_⟩ := copyWalk
    (cost := checkFaultCost (r.state k).cpu.external who buf n d) (answer := 0xfffffffffffffff2)
    o body test status proc stop (by
      intro fl here ptr top cells limit idx addr endPtr perm
      have old := (stackHigh body.flow (by have := stack.words.first.hi; omega)).ram
      have high := (stackHigh fl (by have := body.room.base.hi; omega)).ram
      have invalid := (bad.keep pos (stackStatic body.flow).frame old).keep pos (stackStatic fl).frame high
      dsimp only
      rw [←checkFaultCost_eq (write := d) (who := who) (buf := buf) pos (high.trans old)]
      exact check_leaves_fault (write := d) o here ptr top cells limit idx addr endPtr perm pos cap nw invalid)
  rw [ite_eq_right (by decide)] at pc
  rw [show k + (39 + checkFaultCost (r.state k).cpu.external who buf n d) =
    k+13+4+10+checkFaultCost (r.state k).cpu.external who buf n d+3+9 by omega]
  exact faultReturn o checked pc saved stack low

theorem copyFromUserFault (o : Ordinary r)
    (a : AtCall r k root 0x205970 ret sp (Roles.procAddr who) hub buf (num n))
    (low : ret.toNat < 2 ^ 32) (room : Space (r.state k).cpu.external sp 11)
    (pos : 0 < n) (cap : n ≤ chunkMax)
    (bad : InvalidUserSpan (r.state k).cpu.external who buf n false) :
    let l := k + copyFaultCost (r.state k).cpu.external who buf n false
    Pipes.Back r k l root ret sp ∧
    reg (stage r l) 0 = 0xfffffffffffffff2 ∧
    Flow r k l (StackPart sp) :=
  copyProcedureFault (d := false) (hub := hub) o a low room pos cap bad

theorem copyToUserFault (o : Ordinary r)
    (a : AtCall r k root 0x205b90 ret sp (Roles.procAddr who) buf hub (num n))
    (low : ret.toNat < 2 ^ 32) (room : Space (r.state k).cpu.external sp 11)
    (pos : 0 < n) (cap : n ≤ chunkMax)
    (bad : InvalidUserSpan (r.state k).cpu.external who buf n true) :
    let l := k + copyFaultCost (r.state k).cpu.external who buf n true
    Pipes.Back r k l root ret sp ∧
    reg (stage r l) 0 = 0xfffffffffffffff2 ∧
    Flow r k l (StackPart sp) :=
  copyProcedureFault (d := true) (hub := hub) o a low room pos cap bad

theorem fromReturnOfFault (o : Ordinary r)
    (a : AtCall r k root 0x205970 0x202863 sp (Roles.procAddr who) 0x629980 buf (num n))
    (room : Space (r.state k).cpu.external sp 11)
    (pos : 0 < n) (cap : n ≤ chunkMax)
    (bad : InvalidUserSpan (r.state k).cpu.external who buf n false) :
    let l := k + copyFaultCost (r.state k).cpu.external who buf n false
    FromReturn r k l root sp high n ∧
    reg (stage r l) 0 = 0xfffffffffffffff2 ∧
    Flow r k l (StackPart sp) := by
  obtain ⟨bk, ans, fl⟩ := copyFromUserFault o a (by decide) room pos cap bad
  have spHi : sp.toNat ≤ 0x1600000 := by have := a.cell.hi; omega
  refine ⟨⟨bk, fl.order, ?_, fl.quiet, ?_, (stackHigh fl spHi).ram, ?_⟩, ans, fl⟩
  · intro i ilo ihi x xlo
    exact fl.tick i ilo ihi x (by omega) (fun hs => by have := hs.1; omega)
  · intro x xlo hlive
    exact fl.live x (.inl (by omega)) hlive
  · intro h0
    rw [ans] at h0
    exact False.elim ((by decide : (0xfffffffffffffff2 : Word) ≠ 0) h0)

end Transfer
end JobChannel.HTTPS.Agent.Low

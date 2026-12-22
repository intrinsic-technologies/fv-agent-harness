import Harness.Proofs.ExecVecFrame

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low.Channel.ExecVec
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop ForkBytes
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart)
open _root_.JobChannel.HTTPS.Agent.Low.Sched (M)
open _root_.JobChannel.HTTPS.Agent.Pipes (small_add)
variable {r : KernelRun} {k l j n : Nat} {root ret p q sp a v base : Word}
variable {s : Fin 16} {env : Bool} {P : Word → Prop}

def first (env : Bool) := pc env 0x2019f0
def ptrCall (env : Bool) : Word := if env then 0x201b0f else 0x201a00

private theorem address (o : Ordinary r) (h : Reached r k root (first env))
    (a : Ready r k root sp s base env)
    (vec : env = true → reg (stage r k) 13 = base)
    (offset : reg (stage r k) 14 = num (n*8)) :
    Changed r k root (pc env 0x2019f4) 2 (base + num (n*8)) := by
  have src := a.source
  cases env
  · have z := lea64Step o h 0x4b (by decide) 2 (.sib 12 (some 14) 0 .none)
      (by decide) rfl rfl b2019f0
    have eq : reg (stage r k) 12 = base := src
    change Changed r k root _ 2 (reg (stage r k) 12 + (reg (stage r k) 14 <<< 0) + 0#64) at z
    rw [BitVec.shiftLeft_zero,BitVec.add_zero,eq,offset] at z
    exact z
  · have z := lea64Step o h 0x4b (by decide) 2 (.sib 14 (some 13) 0 .none)
      (by decide) rfl rfl b201b00
    change Changed r k root _ 2 (reg (stage r k) 14 + (reg (stage r k) 13 <<< 0) + 0#64) at z
    rw [BitVec.shiftLeft_zero,BitVec.add_zero,vec rfl,offset,BitVec.add_comm (num (n*8))] at z
    exact z

private theorem destReg (o : Ordinary r) (h : Reached r k root (pc env 0x2019fc))
    (a : Ready r k root sp s base env) :
    Changed r k root (ptrCall env) 6 (target sp) := by
  cases env
  · have z := lea64Step o h 0x48 (by decide) 6 (.base 5 (.d8 0xb0))
      (by decide) rfl rfl b2019fc
    change Changed r k root _ 6 (reg (stage r k) 5 + (0xb0#8).signExtend 64) at z
    rw [a.bp] at z
    exact z
  · have z : Changed r k root 0x201b0f 6 (reg (stage r k) 12) :=
      mov64RRStep o h 0x4c 0xe6 (by decide) rfl b201b0c
    have fst : reg (stage r k) 12 = target sp := a.source.1
    rw [fst] at z
    exact z

private theorem setup (o : Ordinary r) (h : Reached r k root (first env))
    (a : Ready r k root sp s base env)
    (vec : env = true → reg (stage r k) 13 = base)
    (offset : reg (stage r k) 14 = num (n*8)) :
    Reached r (k+4) root (ptrCall env) ∧ Steps r k (k+4) sp ∧
    reg (stage r (k+4)) 7 = Roles.procAddr s ∧ reg (stage r (k+4)) 6 = target sp ∧
    reg (stage r (k+4)) 2 = base + num (n*8) ∧ reg (stage r (k+4)) 1 = 8 ∧
    reg (stage r (k+4)) 13 = reg (stage r k) 13 := by
  have w := address o h a vec offset
  have x : Changed r (k+1) root (pc env 0x2019f9) 1 8 := by
    cases env
    · exact mov32Imm32Step o w.dest 0xb9 (by unfold MovImmOpcode; decide) 8 b2019f4
    · exact mov32Imm32Step o w.dest 0xb9 (by unfold MovImmOpcode; decide) 8 b201b04
  have y : Changed r (k+2) root (pc env 0x2019fc) 7 (reg (stage r (k+2)) 3) := by
    cases env
    · exact mov64RRStep o x.dest 0x48 0xdf (by decide) rfl b2019f9
    · exact mov64RRStep o x.dest 0x48 0xdf (by decide) rfl b201b09
  have f : Steps r k (k+2) sp := (put w (by decide)).trans (put x (by decide))
  have g := f.trans (put y (by decide))
  have z := destReg o y.dest (a.move g)
  exact ⟨z.dest,g.trans (put z (by decide)),
    (z.other 7 (by decide)).trans (y.val.trans ((f.regs 3 (by decide)).trans a.bx)),z.val,
    (z.other 2 (by decide)).trans ((y.other 2 (by decide)).trans ((x.other 2 (by decide)).trans w.val)),
    (z.other 1 (by decide)).trans ((y.other 1 (by decide)).trans x.val),
    (z.other 13 (by decide)).trans ((y.other 13 (by decide)).trans
      ((x.other 13 (by decide)).trans (w.other 13 (by decide))))⟩

theorem callFlow {entry : Word} (a : Locals (M r k) sp)
    (pushed : Pushed r k root entry (execSP sp-8) ret) :
    Flow r k (k+1) (Foot sp) := by
  have lim := a.layout
  have f : Flow r k (k+1) (StackPart (execSP sp)) := .push pushed (sub8Bound a.start)
  exact f.allow fun _ hx => .inl ⟨hx.1,by have := hx.2; omega⟩

theorem callRegs {entry ans : Word} (ptr : reg (stage r k) 4 = execSP sp)
    (pushed : Pushed r k root entry (execSP sp-8) ret)
    (z : SyscallResult r (k+1) l root ret (execSP sp-8) ans P) :
    ∀ i, callee i → reg (stage r l) i = reg (stage r k) i := by
  intro i c
  by_cases eq : i = 4
  · subst i
    rw [z.rsp,BitVec.sub_add_cancel,ptr]
  exact (z.callee _ c eq).trans (pushed.regs _ eq)

theorem stableCallee {i : BitVec 5} (st : StableReg i) : callee i := by
  rcases st with rfl|rfl|rfl|rfl|rfl <;> decide

theorem copyPointer (o : Ordinary r)
    (inv : AtCall r k root 0x205970 ret (execSP sp-8) (Roles.procAddr s) (target sp) v (num 8))
    (low : ret.toNat < 2^32) (room : Space (M r k) (execSP sp-8) 11)
    (a : Locals (M r k) sp) (read : PointerRead r k root s v) :
    ∃ l, SyscallResult r k l root ret (execSP sp-8) (reg (stage r l) 0) (StackPart (saved sp)) ∧
      (reg (stage r l) 0 = 0 ∨ reg (stage r l) 0 = RamfsPath.eft) := by
  have lim := a.layout
  have deep := sub8Bound a.start
  have up : (execSP sp-8).toNat + 8 ≤ (target sp).toNat := by omega
  have sub : ∀ x, StackPart (execSP sp-8) x → StackPart (saved sp) x :=
    fun _ hx => ⟨hx.1,by have := hx.2; omega⟩
  have buf : StackCopy.LocalBuffer (M r k) (target sp) 8 :=
    ⟨a.word.lo,a.word.hi,a.word.live⟩
  have restore {j : Nat} {src : Nat → Word}
      (mv : StackCopy.Moved r k j src (StackCopy.localByte (target sp)) 8 (StackPart (execSP sp-8))) :
      Flow r k j (StackPart (saved sp)) := by
    apply mv.flow.allow
    rintro x (st|⟨i,hi,rfl⟩)
    · exact sub x st
    have lo := buf.lo
    rw [StackPart,buf.addr hi]
    omega
  rcases read with ⟨live,ctx⟩ | ⟨pa,ctx⟩ | bad
  · obtain ⟨z,mv⟩ := StackCopy.copyFromUser o inv low room ctx (by decide) (by decide) buf up
    exact ⟨_,⟨z.dest,by rw [z.ptr,inv.ptr],rfl,z.saved,restore mv⟩,.inl z.answer⟩
  · obtain ⟨z,mv⟩ := StackCopy.HybridBuffers.copyFromUser o inv low room ctx (by decide) (by decide) buf up
    exact ⟨_,⟨z.dest,by rw [z.ptr,inv.ptr],rfl,z.saved,restore mv⟩,.inl z.answer⟩
  · obtain ⟨z,ans,fl⟩ := Transfer.copyFromUserFault o inv low room (by decide) (by decide) bad
    exact ⟨_,⟨z.dest,z.ptr,rfl,z.keep,fl.allow sub⟩,.inr ans⟩

def ptrRet (env : Bool) := ptrCall env + 5

theorem fetchPointer (o : Ordinary r) (h : Reached r k root (first env))
    (a : Ready r k root sp s base env) (vec : env = true → reg (stage r k) 13 = base)
    (offset : reg (stage r k) 14 = num (n*8)) (bound : n < 32) :
    ∃ l, Reached r l root (ptrRet env) ∧ Steps r k l sp ∧
      (reg (stage r l) 0 = 0 ∨ reg (stage r l) 0 = RamfsPath.eft) ∧
      reg (stage r l) 13 = reg (stage r k) 13 := by
  obtain ⟨d,f,di,si,dx,cx,r13⟩ := setup o h a vec offset
  have t := a.move f
  have c : Pushed r (k+4) root 0x205970 (execSP sp-8) (ptrRet env) := by
    cases env
    · exact call o d (by rw [t.ptr]) t.room.fst 0x3f6b b201a00 (by decide)
    · exact call o d (by rw [t.ptr]) t.room.fst 0x3e5c b201b0f (by decide)
  have fl := callFlow t.words c
  have inv : AtCall r (k+5) root 0x205970 (ptrRet env) (execSP sp-8) (Roles.procAddr s)
      (target sp) (base + num (n*8)) (num 8) :=
    ⟨c.dest,c.ptr,c.keep t.room.fst,c.top,(c.regs 7 (by decide)).trans di,
      (c.regs 6 (by decide)).trans si,(c.regs 2 (by decide)).trans dx,(c.regs 1 (by decide)).trans cx⟩
  have acc := t.toAccess.move fl
  obtain ⟨l,z,ans⟩ := copyPointer o inv (by cases env <;> decide)
    (flowSpace fl t.room.rest) acc.words (acc.vector n bound)
  have head : Flow r (k+4) (k+5) (StackPart (execSP sp)) := .push c (sub8Bound t.room.fst)
  have len : used r l = used r (k+4) :=
    (sameUsed z.flow (fun _ e => .inr (by have := e.1; omega))).trans
      (sameUsed head (fun _ e => .inr (by have := e.1; omega)))
  exact ⟨l,z.dest,f.trans ⟨fl.trans (z.flow.allow fun _ => Or.inl),
    fun _ st => callRegs t.ptr c z _ (stableCallee st),by rw [len]; exact id⟩,ans,
    (callRegs t.ptr c z 13 (by decide)).trans r13⟩

end JobChannel.HTTPS.Agent.Low.Channel.ExecVec

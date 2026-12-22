import Harness.Proofs.PollFrame
import Harness.Proofs.NicSysOps

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000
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

variable {who : Fin 16} {buf : Word} {entry n : Nat}

variable {rx tx : Nat}

private theorem pollNetGuard (o : Ordinary r) (h : Reached r k root 0x20879d)
    (hp : reg (stage r k) 14 = 0x20d210)
    (allowed : memLoad (r.state k).cpu.external 0x20d4d0 32 ≠ 0)
    (live : LiveTables (r.state k).cpu.external) :
    Reached r (k+5) root 0x2087b4 ∧ Still r k (k+5) ∧
    ∀ j, j ≠ 1 → reg (stage r (k+5)) j = reg (stage r k) j := by
  have a : Changed r k root 0x2087a2 1 32 :=
    mov32Imm32Step o h 0xb9 (by unfold MovImmOpcode; decide) 32 b20879d
  obtain ⟨b,f⟩ := cmp64Imm32Step o a.dest 0x49 0xfe 0x20d210 (by decide) rfl rfl b2087a2
  have neq : cc (stage r (k+2)) 5 = false := by
    rw [cc,f,condHolds_5,cmpSpec_ZF]
    change (!(reg (stage r (k+1)) 14 == 0x20d210)) = _
    rw [a.other 14 (by decide),hp,beq_self_eq_true]; rfl
  have c := cond8 o b.dest 5 0xb5 false neq b2087a9 (by decide)
  have st : Still r k (k+3) := (a.still.trans b.still).trans c.still
  have rd := live.flow (P := fun _ => False) (.plain st)
  obtain ⟨d,fd⟩ := cmpMem32LowStep o (a := 0x20d4d0) c.dest (.rip 0x4d1e)
    (by decide) rfl rfl 0 b2087ab rfl (rd.backed (by decide) (by decide))
  have z : cc (stage r (k+4)) 4 = false := by
    rw [cc,fd,condHolds_4,cmpSpec_ZF,stillMemLoadEq st _ _ (by decide)]
    exact beq_eq_false_iff_ne.mpr allowed
  have g := cond8 o d.dest 4 0xac false z b2087b2 (by decide)
  refine ⟨g.dest,(st.trans d.still).trans g.still,?_⟩
  intro j ne
  rw [g.regs,d.regs,c.regs,b.regs,a.other j ne]

private theorem pollNetLea (o : Ordinary r) (h : Reached r k root 0x2087ca) :
    Changed r k root 0x2087ce 1 (((reg (stage r k) 14 + 4).setWidth 32).setWidth 64) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x2087ce
    (lea_r32_rex_effect_step 0x2087ca 0x41 (by decide) 1 (.base 14 (.d8 4)) (by decide) rfl rfl)
    (lea_r32_rex_effect_exact 0x2087ca 0x41 (by decide) 1 (.base 14 (.d8 4)) (by decide) rfl rfl)
    h.pc b2087ca rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

private theorem pollNetSelect (o : Ordinary r) (h : Reached r k root 0x2087d0) :
    Changed r k root 0x2087d4 1
      ((if cc (stage r k) 4 then lo (stage r k) 14 else lo (stage r k) 1).setWidth 64) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x2087d4
    (cmov_r32_r32_rex_effect_step 0x2087d0 4 0x41 (by decide) 0xce rfl (cc (stage r k) 4))
    (cmov_r32_r32_rex_effect_exact 0x2087d0 4 0x41 (by decide) 0xce rfl (cc (stage r k) 4))
    ⟨h.pc,rfl⟩ b2087d0 rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

private theorem pollNetMask (o : Ordinary r) (h : Reached r k root 0x2087db) :
    Changed r k root 0x2087dd 1 ((lo (stage r k) 1 &&& lo (stage r k) 3).setWidth 64) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x2087dd
    (and_r32_r32_effect_step 0x2087db 0xd9 rfl)
    (and_r32_r32_effect_exact 0x2087db 0xd9 rfl) h.pc b2087db rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

def pollNetBits (r : KernelRun) (rx tx : Nat) (events : BitVec 16) : BitVec 32 :=
  ((if NicSys.readiness r rx = 0 then 0 else 1) |||
    (if NicSys.spaceAnswer r tx = 0 then 0 else 4)) &&& events.setWidth 32

private theorem boolLow (b : Bool) :
    (!decide ((NicSys.boolWord b).setWidth 32 = 0)) = decide (NicSys.boolWord b ≠ 0) := by
  cases b <;> rfl

private theorem pollNetFinish (o : Ordinary r) (h : Reached r k root 0x2087ca)
    (ptr : reg (stage r k) 4 = sp) (bp : reg (stage r k) 5 = sp + 336)
    (size : Contains (r.state k).cpu.external (sp+264) (num n))
    (proc : reg (stage r k) 13 = Roles.procAddr 0)
    (input : reg (stage r k) 14 = NicSys.boolWord (decide (NicSys.readiness r rx ≠ 0)))
    (output : reg (stage r k) 0 = NicSys.spaceAnswer r tx)
    {events : BitVec 16} (ev : reg (stage r k) 3 = events.setWidth 64) :
    Reached r (k+7) root 0x208760 ∧ reg (stage r (k+7)) 1 = (pollNetBits r rx tx events).setWidth 64 ∧
    reg (stage r (k+7)) 13 = num n ∧ reg (stage r (k+7)) 14 = Roles.procAddr 0 ∧
    reg (stage r (k+7)) 4 = sp ∧ Still r k (k+7) ∧
    ∀ j, j ≠ 1 → j ≠ 13 → j ≠ 14 → reg (stage r (k+7)) j = reg (stage r k) j := by
  have a := pollNetLea o h
  obtain ⟨b,z⟩ := test32SelfStep o a.dest 0xc0 rfl rfl b2087ce
  change cc (stage r (k+2)) 4 = decide (lo (stage r (k+1)) 0 = 0) at z
  rw [lo,a.other 0 (by decide),output] at z
  have c := pollNetSelect o b.dest
  have d : Changed r (k+3) root 0x2087d7 14 (reg (stage r (k+3)) 13) :=
    mov64RRStep o c.dest 0x4d 0xee (by decide) rfl b2087d4
  have pre := (a.still.trans b.still).trans (c.still.trans d.still)
  have addr : (AddrMode.base 5 (.d8 0xb8)).addr (stage r (k+4)) 0x2087db = sp+264 := by
    change reg (stage r (k+4)) 5 + 0xffffffffffffffb8 = _
    rw [d.other 5 (by decide),c.other 5 (by decide),b.regs,a.other 5 (by decide),bp,BitVec.add_assoc]; rfl
  have saved := size.move pre.frame
  have e : Changed r (k+4) root 0x2087db 13 (memLoad (r.state (k+4)).cpu.external (sp+264) 64) :=
    Dispatch.load64Step o d.dest 0x4c (by decide) 5 (.base 5 (.d8 0xb8)) (by decide) rfl rfl b2087d7 addr
      saved.writable.toBacked
  have f := pollNetMask o e.dest
  have g := jump8 o f.dest 0x81 b2087dd (by decide)
  have keep (j : BitVec 5) (j1 : j ≠ 1) (j13 : j ≠ 13) (j14 : j ≠ 14) :
      reg (stage r (k+7)) j = reg (stage r k) j := by
    rw [g.regs,f.other j j1,e.other j j13,d.other j j14,c.other j j1,b.regs,a.other j j1]
  refine ⟨g.dest,?_,?_,?_,(keep 4 (by decide) (by decide) (by decide)).trans ptr,
    pre.trans ((e.still.trans f.still).trans g.still),keep⟩
  · rw [g.regs,f.val,lo,lo,e.other 1 (by decide),e.other 3 (by decide),d.other 1 (by decide),
      d.other 3 (by decide),c.val,lo_of_setWidth64,c.other 3 (by decide),z,lo,lo,
      b.regs,b.regs,b.regs,a.other 14 (by decide),a.val,a.other 3 (by decide),
      lo_of_setWidth64,ev,BitVec.setWidth_setWidth (by decide),input]
    unfold pollNetBits NicSys.spaceAnswer
    cases (decide (NicSys.D r tx NicSys.online 32 ≠ 0)) <;>
      by_cases ready : NicSys.readiness r rx = 0 <;> simp only [ready,ne_eq,decide_false,
        not_true_eq_false] <;> rfl
  · rw [g.regs,f.other 13 (by decide),e.val]; exact saved.value
  · rw [g.regs,f.other 14 (by decide),e.other 14 (by decide),d.val,c.other 13 (by decide),b.regs,
      a.other 13 (by decide),proc]

private theorem pollNetCalls (o : Ordinary r) (env : NicSys.Runtime r root)
    (h : Reached r k root 0x2087b4)
    (ptr : reg (stage r k) 4 = sp) (room : Cell (r.state k).cpu.external (sp-8))
    (deep : NicSys.Room (sp-8)) :
    ∃ m, Reached r (k+1) root 0x209690 ∧ Reached r (m+5) root 0x209490 ∧
      k+1 ≤ m ∧ Reached r (m+12) root 0x2087ca ∧
      reg (stage r (m+12)) 4 = sp ∧ reg (stage r (m+12)) 13 = reg (stage r k) 14 ∧
      reg (stage r (m+12)) 14 = NicSys.boolWord (decide (NicSys.readiness r (k+1) ≠ 0)) ∧
      reg (stage r (m+12)) 0 = NicSys.spaceAnswer r (m+5) ∧
      Flow r k (m+12) (StackPart sp) ∧
      ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 4 → j ≠ 13 → j ≠ 14 →
        reg (stage r (m+12)) j = reg (stage r k) j := by
  have a : Pushed r k root 0x209690 (sp-8) 0x2087b9 :=
    call o h (by rw [ptr]) room 0xed7 b2087b4 (by decide)
  obtain ⟨m,back⟩ := NicSys.nic_rx_ready_full o env a.dest
    (sp := sp-8) (ret := 0x2087b9) ⟨a.ptr,a.top,deep,by decide⟩
  have rxVal : reg (stage r m) 0 = NicSys.readiness r (k+1) := back.val
  have rxPtr : reg (stage r m) 4 = sp-8+8 := back.stack
  have rxKeep : ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 4 → reg (stage r m) j = reg (stage r (k+1)) j := back.keep
  have first := (Flow.push a (sub8Bound room)).trans
    (ioWiden back.flow (sub8_le room (Nat.le_refl _)))
  have b : Changed r m root 0x2087bc 13 (reg (stage r m) 14) :=
    mov64RRStep o back.dest 0x4d 0xf5 (by decide) rfl b2087b9
  have c : Changed r (m+1) root 0x2087bf 14 0 := xor32SelfRexStep o b.dest 0x45 0xf6 (by decide) rfl rfl b2087bc
  obtain ⟨d,z⟩ := test32SelfStep o c.dest 0xc0 rfl rfl b2087bf
  have nz : cc (stage r (m+3)) 5 = decide (NicSys.readiness r (k+1) ≠ 0) := by
    have z' := NicSys.negZ z
    change cc (stage r (m+3)) 5 = !decide (lo (stage r (m+2)) 0 = 0) at z'
    rw [z',lo,c.other 0 (by decide),b.other 0 (by decide),rxVal]
    unfold NicSys.readiness
    dsimp only
    split
    · rfl
    · exact boolLow _
  have e : Changed r (m+3) root 0x2087c5 14
      (mergeGPR 8 (if decide (NicSys.readiness r (k+1) ≠ 0) then 1 else 0) (reg (stage r (m+3)) 14)) :=
    setccRexStep o d.dest 5 0x41 0xc6 (by decide) rfl _ nz b2087c1
  have pos : reg (stage r (m+4)) 4 = sp := by
    rw [e.other 4 (by decide),d.regs,c.other 4 (by decide),b.other 4 (by decide),rxPtr,
      BitVec.sub_add_cancel]
  have pre := first.trans (.plain ((b.still.trans c.still).trans (d.still.trans e.still)))
  have f : Pushed r (m+4) root 0x209490 (sp-8) 0x2087ca :=
    call o e.dest (by rw [pos]) (pre.cell room) 0xcc6 b2087c5 (by decide)
  have done := NicSys.nic_tx_space_full o env f.dest (sp := sp-8) (ret := 0x2087ca)
    ⟨f.ptr,f.top,deep,by decide⟩
  have txKeep : ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 4 → reg (stage r (m+12)) j = reg (stage r (m+5)) j := done.keep
  have full := (pre.trans (Flow.push f (sub8Bound room))).trans (ioWiden done.flow (sub8_le room (Nat.le_refl _)))
  refine ⟨m,a.dest,f.dest,back.flow.order,done.dest,done.stack.trans (BitVec.sub_add_cancel _ _),?_,?_,
    done.val,full,?_⟩
  · rw [txKeep 13 (by decide) (by decide) (by decide),f.regs 13 (by decide),e.other 13 (by decide),
      d.regs,c.other 13 (by decide),b.val,rxKeep 14 (by decide) (by decide) (by decide),a.regs 14 (by decide)]
  · rw [txKeep 14 (by decide) (by decide) (by decide),f.regs 14 (by decide),e.val,d.regs,c.val,
      NicSys.setWord]
  · intro j j0 j1 j4 j13 j14
    rw [txKeep j j0 j1 j4,f.regs j j4,e.other j j14,d.regs,c.other j j14,b.other j j13,
      rxKeep j j0 j1 j4,a.regs j j4]

structure PollSamples (r : KernelRun) (k l : Nat) (root : Word) (rx tx : Nat) : Prop where
  rxTime : rx = k+13
  rxCall : Reached r rx root 0x209690
  txTime : rx + 5 ≤ tx
  txCall : Reached r tx root 0x209490
  done : l = tx + 14

theorem pollOne_net (o : Ordinary r) (env : NicSys.Runtime r root)
    (h : Reached r k root 0x20877c)
    (slot : Cell (r.state k).cpu.external (pollRecord (stage r k)))
    (fd : memLoad (r.state k).cpu.external (pollRecord (stage r k)) 32 = 0x400)
    (proc : reg (stage r k) 14 = Roles.procAddr 0)
    (allowed : memLoad (r.state k).cpu.external 0x20d4d0 32 ≠ 0)
    (live : LiveTables (r.state k).cpu.external)
    (ptr : reg (stage r k) 4 = sp) (bp : reg (stage r k) 5 = sp+336)
    (count : reg (stage r k) 13 = num n)
    (saved : Contains (r.state k).cpu.external (sp+264) (num n))
    (above : sp.toNat ≤ (sp+264).toNat)
    (room : Cell (r.state k).cpu.external (sp-8)) (deep : NicSys.Room (sp-8)) :
    ∃ l rx tx, PollSamples r k l root rx tx ∧
      PollOne r k l root (pollNetBits r rx tx
        (memLoad (r.state k).cpu.external (pollRecord (stage r k)+4) 16)) := by
  obtain ⟨guard,_,ev,pre,kept⟩ := pollOne_positive o h slot fd (by decide)
  rw [ite_eq_left rfl] at guard
  obtain ⟨loc,st,gs⟩ := pollNetGuard o guard
    ((kept 14 (by decide) (by decide) (by decide)).trans proc)
    (by rw [stillMemLoadEq pre _ _ (by decide)]; exact allowed)
    (live.flow (P := fun _ => False) (.plain pre))
  have setup := pre.trans st
  have keep (j : BitVec 5) (j0 : j ≠ 0) (j1 : j ≠ 1) (j3 : j ≠ 3) :
      reg (stage r (k+12)) j = reg (stage r k) j :=
    (gs j j1).trans (kept j j0 j1 j3)
  obtain ⟨m,rxCall,txCall,order,dest,pos,who,input,output,flow,regs⟩ := pollNetCalls o env loc
    ((keep 4 (by decide) (by decide) (by decide)).trans ptr) (room.transport setup.frame) deep
  have all := (Flow.plain setup).trans flow
  have spill := flowContains all saved (fun i lt hit => by
    have := hit.2; have := saved.hi
    have := small_add (a := sp+264) (i := i) (by omega)
    omega)
  obtain ⟨done,val,sz,src,ptr',tail,rest⟩ := pollNetFinish o dest pos
    ((regs 5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((keep 5 (by decide) (by decide) (by decide)).trans bp)) spill
    (who.trans ((keep 14 (by decide) (by decide) (by decide)).trans proc)) input output
    ((regs 3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((gs 3 (by decide)).trans ev))
  refine ⟨_,_,_,⟨rfl,rxCall,by omega,txCall,rfl⟩,done,val,by rw [ptr]; exact all.trans (.plain tail),?_⟩
  intro j j0 j1 _ j3
  by_cases j4 : j = 4
  · subst j; exact ptr'.trans ptr.symm
  by_cases j13 : j = 13
  · subst j; exact sz.trans count.symm
  by_cases j14 : j = 14
  · subst j; exact src.trans proc.symm
  exact (rest j j1 j13 j14).trans ((regs j j0 j1 j4 j13 j14).trans (keep j j0 j1 j3))

end JobChannel.HTTPS.Agent.Low

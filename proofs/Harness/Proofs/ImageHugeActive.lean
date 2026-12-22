import Harness.Proofs.ImageHugeCopy
import Harness.Proofs.ImageHugeRegs
import X86Proofs.Instructions.Add.Generated.RM.Triple
import X86Proofs.Instructions.Or.Generated.Imm32.Triple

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
namespace Channel
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open _root_.JobChannel.HTTPS.Agent.Low.Dispatch (procAddr_val)
open _root_.JobChannel.HTTPS.Agent.Pipes (small_add Stationary)
variable {root ret sp : Word} {r : KernelRun} {k l : Nat} {P : Word → Prop}
variable {m m' : Ram} {slot : Fin 16}
open ForkBytes Dispatch
open Sched (M R)
variable {a b p q x y : Word} {i j n u : Nat} {src dst : Fin 16}

private theorem addHugeBase (o : Ordinary r) (h : Reached r k root 0x20bd2e)
    (bp : reg (stage r k) 5 = b) (base : Contains (M r k) (b-56) a) :
    Changed r k root 0x20bd32 14 (reg (stage r k) 14 + a) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let am : AddrMode := .base 5 (.d8 0xc8)
  have loc : am.addr (stage r k) 0x20bd32 = b-56 := by
    change reg (stage r k) 5 + (0xc8#8).signExtend 64 = _
    rw [bp,BitVec.sub_eq_add_neg]; rfl
  have rd := base.writable.1.busData
  rw [←loc] at rd
  obtain ⟨t,step,e⟩ := plain h 0x20bd32
    (add_r64_m64_effect_step_data 0x20bd2e 0x4c (by decide) 6 am (by decide) rfl rfl)
    (add_r64_m64_effect_exact_data 0x20bd2e 0x4c (by decide) 6 am (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ (by
      rw [show (0x4c :: 3 :: am.modrm 6 :: am.tail) = [0x4c,3,0x75,0xc8] by decide]
      exact b20bd2e) rfl rfl
  have val : reg t 14 = reg (stage r k) 14 +
      memLoad (stage r k).external (am.addr (stage r k) 0x20bd32) 64 := e.writes
  rw [Backed.load (n := 64) rd,stage_ram,loc,base.value] at val
  refine Fetched.change step o val ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.flags,.rip]; simp; exact ne) rfl

private theorem hugeCopyNop (o : Ordinary r) (h : Reached r k root 0x20bd35) :
    Retained r k root 0x20bd40 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let am : AddrMode := .sib 0 (some 0) 0 (.d32 0)
  let pre : List UInt8 := [0x66,0x66,0x2e]
  have hlen : nopMemLen pre am = 11 := by decide
  obtain ⟨_,step,e⟩ := plain h 0x20bd40
    (nop_m_effect_step 0x20bd35 pre (by decide) (by decide) am (by decide) (by decide) (by decide))
    (nop_m_effect_exact 0x20bd35 pre (by decide) (by decide) am (by decide) (by decide) (by decide))
    h.pc (by rw [show encodeNopM pre am = [0x66,0x66,0x2e,0x0f,0x1f,0x84,0,0,0,0,0] by decide]
             exact b20bd35) (by rw [hlen]; rfl) rfl
  exact Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl)

theorem hugeCopyStart (o : Ordinary r) (h : Reached r k root 0x20bd1a)
    (g : ImageHugeRegs r k sp b dst src i) (locals : ImageHugeLocals (M r k) sp b dst src)
    (lt : i < 16384) (word : reg (stage r k) 15 = a) :
    Reached r (k+7) root 0x20bd40 ∧ Still r k (k+7) ∧
      HugeCopyRegs r (k+7) sp b dst i (fromPte a) 0 := by
  have t := op20bd1a o h
  have v := op20bd24 o t.dest
  have x : Changed r (k+2) root 0x20bd2a 14 (reg (stage r (k+2)) 3) :=
    mov64RRStep o v.dest 0x49 0xde (by decide) rfl b20bd27
  have y : Changed r (k+3) root 0x20bd2e 14 (reg (stage r (k+3)) 14 <<< 21) :=
    VmClock.hugeShl o x.dest 0x49 0xe6 21 (by decide) rfl rfl b20bd2a
  have pre := ((t.still.trans v.still).trans x.still).trans y.still
  have z := addHugeBase o y.dest
    (by rw [y.other 5 (by decide),x.other 5 (by decide),v.other 5 (by decide),t.other 5 (by decide),g.frame])
    (locals.base.move pre.frame)
  have c : Changed r (k+5) root 0x20bd35 12 0 :=
    xor32SelfRexStep o z.dest 0x45 0xe4 (by decide) rfl rfl b20bd32
  have d := hugeCopyNop o c.dest
  have eq (j : BitVec 5) (ax : j ≠ 0) (h12 : j ≠ 12) (h14 : j ≠ 14) (h15 : j ≠ 15) :
      reg (stage r (k+7)) j = reg (stage r k) j := by
    rw [d.regs,c.other j h12,z.other j h14,y.other j h14,x.other j h14,v.other j h15,t.other j ax]
  refine ⟨d.dest,pre.trans ((z.still.trans c.still).trans d.still),
    (eq 3 (by decide) (by decide) (by decide) (by decide)).trans g.idx,
    (eq 4 (by decide) (by decide) (by decide) (by decide)).trans g.ptr,
    (eq 5 (by decide) (by decide) (by decide) (by decide)).trans g.frame,?_,
    (eq 13 (by decide) (by decide) (by decide) (by decide)).trans g.page,?_,?_⟩
  · exact (d.regs 12).trans c.val
  · rw [d.regs,c.other 14 (by decide),z.val,y.val,x.val,v.other 3 (by decide),t.other 3 (by decide),
      g.idx,imageHugeOffset dst lt]
  · rw [d.regs,c.other 15 (by decide),z.other 15 (by decide),y.other 15 (by decide),x.other 15 (by decide),
      v.val,t.other 15 (by decide),t.val,word]; rfl

private theorem hugeCopyFlags (o : Ordinary r) (h : Reached r k root 0x20bd61) :
    Changed r k root 0x20bd68 14 (reg (stage r k) 14 ||| 0xe7) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x20bd68
    (or_r64_imm32_effect_step 0x20bd61 0x49 0xce 0xe7 (by decide) rfl rfl)
    (or_r64_imm32_effect_exact 0x20bd61 0x49 0xce 0xe7 (by decide) rfl rfl)
    h.pc b20bd61 rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.flags,.rip]; simp; exact ne) rfl

theorem hugeCopyCommit (o : Ordinary r) (h : Reached r k root 0x20bd61)
    (g : HugeCopyRegs r k sp b dst i a 512) (locals : ImageHugeLocals (M r k) sp b dst src)
    (map : ForkMap r k root dst) (imgs : Images (M r k) dst src) (lt : i < 16384) :
    Reached r (k+6) root 0x20bcf0 ∧ ImageHugeRegs r (k+6) sp b dst src i ∧
    Flow r k (k+6) (RangeMask (ptCell dst (16384+i)) 8) ∧
    imageEntry (M r (k+6)) dst (16384+i) = hugeFrame dst i ||| 0xe7 := by
  have t := hugeCopyFlags o h
  have tgt := locals.target.move t.still.frame
  have x : Changed r (k+1) root 0x20bd6c 1 (memLoad (M r (k+1)) (b-48) 64) :=
    load64Step o t.dest 0x48 (by decide) 1 (.base 5 (.d8 0xd0)) (by decide) rfl rfl b20bd68 (a := b-48)
      (by change reg (stage r (k+1)) 5 + (0xd0#8).signExtend 64 = _
          rw [t.other 5 (by decide),g.frame,BitVec.sub_eq_add_neg]; rfl) tgt.writable.1
  have target := x.val.trans tgt.value
  have pre := Flow.plain (P := fun _ => False) (t.still.trans x.still)
  have cell := imgs.hugeTarget i lt
  have wr := store20bd6c o x.dest (map.flow pre (fun _ _ => id)) (cell.flow pre)
    (fun _ hx hit => hit.2 (hugeCellContain dst lt hx))
    (by rw [target,x.other 3 (by decide),t.other 3 (by decide),g.idx,imageHugeAddr dst lt])
  have mid := pre.allow (Q := RangeMask (ptCell dst (16384+i)) 8) (fun _ h => False.elim h)
  have tr := mid.trans wr.flow
  have safe {w v : Word} (c : Contains (M r k) w v) : Contains (M r (k+3)) w v := by
    refine ⟨tr.cell c.toCell,?_⟩
    have := hugeCellNat dst lt; have := ptNat dst
    exact (keepLoad tr _ _ c.hi (by
      intro x hx hit; have := c.hi; unfold RangeMask at *; omega)).trans c.value
  have lim := safe locals.limit
  have y : Changed r (k+3) root 0x20bd74 14 (memLoad (M r (k+3)) (b-72) 64) :=
    load64Step o wr.dest 0x4c (by decide) 6 (.base 5 (.d8 0xb8)) (by decide) rfl rfl b20bd70 (a := b-72)
      (by change reg (stage r (k+3)) 5 + (0xb8#8).signExtend 64 = _
          rw [wr.regs,x.other 5 (by decide),t.other 5 (by decide),g.frame,BitVec.sub_eq_add_neg]; rfl)
      lim.writable.1
  have srcptr := (safe locals.source).move y.still.frame
  have z : Changed r (k+4) root 0x20bd78 0 (memLoad (M r (k+4)) (b-64) 64) :=
    load64Step o y.dest 0x48 (by decide) 0 (.base 5 (.d8 0xc0)) (by decide) rfl rfl b20bd74 (a := b-64)
      (by change reg (stage r (k+4)) 5 + (0xc0#8).signExtend 64 = _
          rw [y.other 5 (by decide),wr.regs,x.other 5 (by decide),t.other 5 (by decide),g.frame,
            BitVec.sub_eq_add_neg]; rfl) srcptr.writable.1
  have jmp := jump32 o z.dest 0xffffff73 b20bd78 (by decide)
  have tail := y.still.trans (z.still.trans jmp.still)
  have eq (j : BitVec 5) (ax : j ≠ 0) (cx : j ≠ 1) (h14 : j ≠ 14) :
      reg (stage r (k+6)) j = reg (stage r k) j := by
    rw [jmp.regs,z.other j ax,y.other j h14,wr.regs,x.other j cx,t.other j h14]
  refine ⟨jmp.dest,⟨(eq 3 (by decide) (by decide) (by decide)).trans g.idx,
    (eq 4 (by decide) (by decide) (by decide)).trans g.ptr,(eq 5 (by decide) (by decide) (by decide)).trans g.frame,
    (jmp.regs 0).trans (z.val.trans srcptr.value),?_,?_,
    (eq 13 (by decide) (by decide) (by decide)).trans g.target⟩,tr.trans (.plain tail),?_⟩
  · rw [jmp.regs,z.other 1 (by decide),y.other 1 (by decide),wr.regs,target]
  · rw [jmp.regs,z.other 14 (by decide),y.val,lim.value]
  · have val := ((cell.flow tr).eq (P := fun _ => False) (.plain tail) (fun _ _ => id)).trans wr.val
    rw [x.other 14 (by decide),t.val,g.entry] at val
    exact val

end Channel
end JobChannel.HTTPS.Agent.Low

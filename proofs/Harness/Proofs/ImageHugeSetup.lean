import Harness.Proofs.ImageHugeRegs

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

private theorem imageTableConstant (o : Ordinary r) (h : Reached r k root 0x20bcbb) :
    Changed r k root 0x20bcc5 1 0xffff800000003000 ∧ flags (stage r (k+1)) = flags (stage r k) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x20bcc5
    (mov_r64_imm64_effect_step 0x20bcbb 0x48 0xb9 (by decide) (by unfold MovImmOpcode; decide) 0xffff800000003000)
    (mov_r64_imm64_effect_exact 0x20bcbb 0x48 0xb9 (by decide) (by unfold MovImmOpcode; decide) 0xffff800000003000)
    h.pc b20bcbb rfl rfl
  refine ⟨Fetched.change step o e.writes ?_,?_⟩
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl
  · rw [(Fetched.result step o).next o]
    exact e.agrees.agree .flags (by simp) rfl

private theorem imageTableAlias (o : Ordinary r) (h : Reached r k root 0x20bcc5) :
    Changed r k root 0x20bccd 1 (reg (stage r k) 1 + (reg (stage r k) 2 <<< 0) + 0x20000) ∧
    flags (stage r (k+1)) = flags (stage r k) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let am : AddrMode := .sib 1 (some 2) 0 (.d32 0x20000)
  obtain ⟨_,step,e⟩ := plain h 0x20bccd
    (lea_r64_effect_step 0x20bcc5 0x48 (by decide) 1 am (by decide) rfl rfl)
    (lea_r64_effect_exact 0x20bcc5 0x48 (by decide) 1 am (by decide) rfl rfl)
    h.pc (by
      rw [show (0x48 :: 0x8d :: am.modrm 1 :: am.tail) = [0x48,0x8d,0x8c,0x11,0,0,2,0] by decide]
      exact b20bcc5) rfl rfl
  refine ⟨Fetched.change step o e.writes ?_,?_⟩
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl
  · rw [(Fetched.result step o).next o]
    exact e.agrees.agree .flags (by simp) rfl

theorem imageHugeSelect (o : Ordinary r) (h : Reached r k root 0x20bca9)
    (g : ImageRegs r k sp b dst src 16384) (tgt : Contains (M r k) (b-48) (c6iMetalLayout.slotPml4 dst)) :
    Reached r (k+7) root 0x20bcd1 ∧ Still r k (k+7) ∧
    ImageRegs r (k+7) sp b dst src 16384 ∧ reg (stage r (k+7)) 1 = imageHugeTable dst := by
  have t : Changed r k root 0x20bcad 2 (memLoad (M r k) (b-48) 64) :=
    load64Step o h 0x48 (by decide) 2 (.base 5 (.d8 0xd0)) (by decide) rfl rfl b20bca9 (a := b-48)
      (by change reg (stage r k) 5 + (0xd0#8).signExtend 64 = _
          rw [g.frame,BitVec.sub_eq_add_neg]; rfl) tgt.writable.1
  have u : Changed r (k+1) root 0x20bcb4 0 (reg (stage r (k+1)) 2 + 0x23000) :=
    lea64Step o t.dest 0x48 (by decide) 0 (.base 2 (.d32 0x23000)) (by decide) rfl rfl b20bcad
  have v : Changed r (k+2) root 0x20bcb7 1 (reg (stage r (k+2)) 0) :=
    mov64RRStep o u.dest 0x48 0xc1 (by decide) rfl b20bcb4
  obtain ⟨w,nz⟩ := Trap.shr64Imm8Step o v.dest 0x48 0xe9 32 (by decide) rfl rfl b20bcb7
  obtain ⟨x,stable⟩ := imageTableConstant o w.dest
  obtain ⟨y,stable'⟩ := imageTableAlias o x.dest
  have z : Changed r (k+6) root 0x20bcd1 1
      (if cc (stage r (k+6)) 4 then reg (stage r (k+6)) 0 else reg (stage r (k+6)) 1) :=
    VmClock.hugeCmov o y.dest 4 0x48 0xc8 (by decide) rfl b20bccd
  have result : reg (stage r (k+2)) 0 = imageHugeTable dst := by rw [u.val,t.val,tgt.value]; rfl
  have low : imageHugeTable dst >>> 32 = 0 := by
    exact (by decide +kernel : ∀ s, imageHugeTable s >>> 32 = 0) dst
  have zero : cc (stage r (k+6)) 4 = true := by
    have f : cc (stage r (k+4)) 5 = !((reg (stage r (k+3)) 1 >>> 32) == 0) := nz (by decide)
    rw [v.val,result,low,cc,condHolds_5] at f
    have e := congrArg Bool.not f
    simp only [Bool.not_not] at e
    rw [cc,stable',stable,condHolds_4,e]; rfl
  have hd := ((t.still.trans u.still).trans v.still).trans w.still
  refine ⟨z.dest,hd.trans ((x.still.trans y.still).trans z.still),g.move ?_,?_⟩
  · intro j hj
    have n0 : j ≠ 0 := by rintro rfl; exact (by decide : ¬callee 0) hj
    have n1 : j ≠ 1 := by rintro rfl; exact (by decide : ¬callee 1) hj
    have n2 : j ≠ 2 := by rintro rfl; exact (by decide : ¬callee 2) hj
    rw [z.other j n1,y.other j n1,x.other j n1,w.other j n1,v.other j n1,u.other j n0,t.other j n2]
  · rw [z.val,zero,ite_eq_left rfl,y.other 0 (by decide),x.other 0 (by decide),w.other 0 (by decide),
      v.other 0 (by decide),result]

theorem imageSpillSpace (cells : Space m (b-40) 7) : Cell m (b-72) ∧ Space m (b-80) 2 := by
  have first : b-40-8-8-8-8 = b-72 := by simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
  have second : b-40-8-8-8-8-8 = b-80 := by simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
  rw [←first,←second]
  exact ⟨cells.rest.rest.rest.fst,cells.rest.rest.rest.rest.rest⟩

theorem imageHugeSpill (o : Ordinary r) (h : Reached r k root 0x20bcd1)
    (g : ImageRegs r k sp b dst src 16384) (cx : reg (stage r k) 1 = imageHugeTable dst)
    (lo : 96 ≤ b.toNat) (rsp : sp = b - 80)
    (cell : Cell (M r k) (b-72)) (tgt : Cell (M r k) (b-48))
    (base : Contains (M r k) (b-56) (c6iMetalLayout.slotBase dst))
    (srcptr : Contains (M r k) (b-64) (imageHugeTable src)) :
    Reached r (k+8) root 0x20bd03 ∧ ImageHugeRegs r (k+8) sp b dst src 0 ∧
    ImageHugeLocals (M r (k+8)) sp b dst src ∧ Flow r k (k+8) (StackPart (b-40)) := by
  have t : Changed r k root 0x20bcd5 13 (memLoad (M r k) (b-56) 64) :=
    load64Step o h 0x4c (by decide) 5 (.base 5 (.d8 0xc8)) (by decide) rfl rfl b20bcd1 (a := b-56)
      (by change reg (stage r k) 5 + (0xc8#8).signExtend 64 = _
          rw [g.frame,BitVec.sub_eq_add_neg]; rfl) base.writable.1
  have v : Changed r (k+1) root 0x20bcdc 13 (reg (stage r (k+1)) 13 + 0x4000000) :=
    VmClock.hugeAddImm o t.dest 0x49 0xc5 0x4000000 (by decide) rfl rfl b20bcd5
  have p := Flow.plain (P := fun _ => False) (t.still.trans v.still)
  have base' := p.cell base.toCell
  have va : reg (stage r (k+2)) 13 = imageHugeBase dst := by rw [v.val,t.val,base.value]; rfl
  obtain ⟨d1,w1,_,_,g1,fl1⟩ := Trap.store64Step o v.dest 0x4c (by decide) (.base 5 (.d8 0xc8))
    (by decide) rfl rfl 5 b20bcdc (dst := b-56)
    (by change reg (stage r (k+2)) 5 + (0xc8#8).signExtend 64 = _
        rw [v.other 5 (by decide),t.other 5 (by decide),g.frame,BitVec.sub_eq_add_neg]; rfl)
    base'.writable base'.hi
  have hd := (p.allow (Q := RangeMask (b-56) 8) (fun _ e => False.elim e)).trans fl1
  have z : Changed r (k+3) root 0x20bce2 3 0 := xor32SelfStep o d1 0xdb rfl rfl b20bce0
  have src' := (Flow.plain (P := fun _ => False) z.still).cell (hd.cell srcptr.toCell)
  have rd : Changed r (k+4) root 0x20bce6 0 (memLoad (M r (k+4)) (b-64) 64) :=
    load64Step o z.dest 0x48 (by decide) 0 (.base 5 (.d8 0xc0)) (by decide) rfl rfl b20bce2 (a := b-64)
      (by change reg (stage r (k+4)) 5 + (0xc0#8).signExtend 64 = _
          rw [z.other 5 (by decide),g1,v.other 5 (by decide),t.other 5 (by decide),g.frame,
            BitVec.sub_eq_add_neg]; rfl) src'.writable.1
  have pre := hd.trans (.plain (z.still.trans rd.still))
  have eq (j : BitVec 5) (n0 : j ≠ 0) (n3 : j ≠ 3) (n13 : j ≠ 13) :
      reg (stage r (k+5)) j = reg (stage r k) j := by
    rw [rd.other j n0,z.other j n3,g1,v.other j n13,t.other j n13]
  have bp := (eq 5 (by decide) (by decide) (by decide)).trans g.frame
  have cell' := pre.cell cell
  obtain ⟨d2,w2,_,_,g2,fl2⟩ := Trap.store64Step o rd.dest 0x4c (by decide) (.base 5 (.d8 0xb8))
    (by decide) rfl rfl 6 b20bce6 (dst := b-72)
    (by change reg (stage r (k+5)) 5 + (0xb8#8).signExtend 64 = _
        rw [bp,BitVec.sub_eq_add_neg]; rfl) cell'.writable cell'.hi
  have tgt' := fl2.cell (pre.cell tgt)
  obtain ⟨d3,w3,_,_,g3,fl3⟩ := Trap.store64Step o d2 0x48 (by decide) (.base 5 (.d8 0xd0))
    (by decide) rfl rfl 1 b20bcea (dst := b-48)
    (by change reg (stage r (k+6)) 5 + (0xd0#8).signExtend 64 = _
        rw [g2,bp,BitVec.sub_eq_add_neg]; rfl) tgt'.writable tgt'.hi
  have jmp := jump8 o d3 0x13 b20bcee (by decide)
  have pos := imageSpillNat lo
  have eq1 : memLoad (M r (k+3)) (b-56) 64 = reg (stage r (k+2)) 13 :=
    memLoad_after_store_self w1 base.hi (by decide) (by decide)
  have eq2 : memLoad (M r (k+6)) (b-72) 64 = reg (stage r (k+5)) 14 :=
    memLoad_after_store_self w2 cell.hi (by decide) (by decide)
  have eq3 : memLoad (M r (k+7)) (b-48) 64 = reg (stage r (k+6)) 1 :=
    memLoad_after_store_self w3 tgt.hi (by decide) (by decide)
  have tail := fl3.trans (.plain jmp.still)
  have whole := (pre.join fl2).join tail
  have source : reg (stage r (k+5)) 0 = imageHugeTable src := by
    rw [rd.val]
    exact (keepLoad (hd.trans (.plain z.still)) _ _ srcptr.hi
      (by intro x hx hit; unfold RangeMask at *; omega)).trans srcptr.value
  have target := (eq 1 (by decide) (by decide) (by decide)).trans cx
  have limit := (eq 14 (by decide) (by decide) (by decide)).trans g.limit
  have same (j : BitVec 5) : reg (stage r (k+8)) j = reg (stage r (k+5)) j := by rw [jmp.regs,g3,g2]
  refine ⟨jmp.dest,⟨?_,?_,(same 5).trans bp,(same 0).trans source,(same 1).trans target,
    (same 14).trans limit,?_⟩,⟨rsp,lo,⟨whole.cell tgt,?_⟩,⟨whole.cell base.toCell,?_⟩,
    ⟨whole.cell srcptr.toCell,?_⟩,⟨whole.cell cell,?_⟩⟩,whole.allow ?_⟩
  · rw [same,rd.other 3 (by decide),z.val]; rfl
  · rw [same,eq 4 (by decide) (by decide) (by decide),g.ptr]
  · rw [same,rd.other 13 (by decide),z.other 13 (by decide),g1,va]; rfl
  · exact (stillMemLoadEq jmp.still _ _ tgt.hi).trans (eq3.trans ((g2 1).trans target))
  · have post := ((Flow.plain (z.still.trans rd.still)).trans fl2).join tail
    exact (keepLoad post _ _ base.hi (by intro x hx hit; unfold RangeMask at *; omega)).trans (eq1.trans va)
  · exact (keepLoad whole _ _ srcptr.hi (by intro x hx hit; unfold RangeMask at *; omega)).trans srcptr.value
  · exact (keepLoad tail _ _ cell.hi (by intro x hx hit; unfold RangeMask at *; omega)).trans (eq2.trans limit)
  · have := tgt.lo; have := base.lo; have := cell.lo
    intro x hit
    unfold StackPart
    unfold RangeMask at hit
    omega

end Channel
end JobChannel.HTTPS.Agent.Low

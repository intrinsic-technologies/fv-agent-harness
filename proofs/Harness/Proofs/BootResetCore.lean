import Harness.Proofs.ProcReset
import Harness.Proofs.ImageCommit

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace JobChannel.HTTPS.Agent.Release

open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Low Low.Loop Low.Channel
open Low.Sched (M D R)
open Low.Direct (Flow StackPart Protected)

variable {r : KernelRun} {k l depth : Nat} {root ret sp : Word} {s : Fin 16}

section Reset
open Low.Dispatch (tfBase tfBase_val procAddr_val store64Step store32ImmStep)
variable {slot : Fin 16} {bp info ip : Word}

private theorem inlineZero (o : Ordinary r) (h : Reached r k root 0x2017b4)
    (live : LiveTables (M r k)) (ptr : reg (stage r k) 4 = sp)
    (room : Space (M r k) sp 2) (bx : reg (stage r k) 3 = Roles.procAddr slot)
    (arg : reg (stage r k) 15 = info) (src : Backed (M r k) info 8) :
    ∃ l, Reached r l root 0x2017ca ∧
      reg (stage r l) 14 = D r k info 64 ∧
      (∀ j, callee j → j ≠ 14 → reg (stage r l) j = reg (stage r k) j) ∧
      Flow r k l (ByteWrites sp (tfBase slot) 176) := by
  have t0 : Changed r k root 0x2017b7 14 (D r k info 64) :=
    Dispatch.load64Step o h 0x4d (by decide) 6 (.base 15 .none) (by decide) rfl rfl
      ElfExec.b2017b4 (by change reg (stage r k) 15 + 0 = _; rw [arg]; exact BitVec.add_zero _) src
  have t1 : Changed r (k+1) root 0x2017be 7 (reg (stage r (k+1)) 3 + 512) :=
    lea64Step o t0.dest 0x48 (by decide) 7 (.base 3 (.d32 512)) (by decide) rfl rfl ElfExec.b2017b7
  have t2 : Changed r (k+2) root 0x2017c3 2 176 :=
    mov32Imm32Step o t1.dest 0xba (by unfold MovImmOpcode; decide) 176 ElfExec.b2017be
  have t3 : Changed r (k+3) root 0x2017c5 6 0 := xor32SelfStep o t2.dest 0xf6 rfl rfl ElfExec.b2017c3
  have f : Flow r k (k+4) (fun _ => False) :=
    .plain ((t0.still.trans t1.still).trans (t2.still.trans t3.still))
  have args : ByteArgs (M r (k+4)) false (tfBase slot) 0 176 :=
    ⟨procSpan (live.flow f) slot 512 176 (by decide),by intro h; contradiction,
      by intro h; contradiction,fun _ => rfl,by decide,by decide⟩
  have p : reg (stage r (k+4)) 4 = sp := by
    rw [t3.other 4 (by decide),t2.other 4 (by decide),
      t1.other 4 (by decide),t0.other 4 (by decide),ptr]
  obtain ⟨l,d,keep,body,_⟩ := callBytes o t3.dest p (flowSpace f room) args
    (by rw [t3.other 7 (by decide),t2.other 7 (by decide),t1.val,t0.other 3 (by decide),bx]; rfl)
    t3.val ((t3.other 2 (by decide)).trans t2.val) 0x5726 ElfExec.b2017c5 rfl (by decide)
  refine ⟨l,d,?_,?_,(f.allow fun _ => False.elim).trans body⟩
  · rw [keep 14 (by decide),t3.other 14 (by decide),t2.other 14 (by decide),
      t1.other 14 (by decide),t0.val]
  · intro j hc ne
    rw [keep j hc,t3.other j (by rintro rfl; exact (by decide : ¬callee 6) hc),
      t2.other j (by rintro rfl; exact (by decide : ¬callee 2) hc),
      t1.other j (by rintro rfl; exact (by decide : ¬callee 7) hc),t0.other j ne]

private theorem inlineFields (o : Ordinary r) (h : Reached r k root 0x2017ca)
    (live : LiveTables (M r k)) (bx : reg (stage r k) 3 = Roles.procAddr slot)
    (r14 : reg (stage r k) 14 = ip) (rbp : reg (stage r k) 5 = bp)
    (saved : Cell (M r k) (bp-48)) :
    Reached r (k+7) root 0x201808 ∧
    (∀ j, j ≠ 0 → reg (stage r (k+7)) j = reg (stage r k) j) ∧
    Flow r k (k+7) (ResetFields slot) ∧
    D r (k+7) (fieldAt slot 648) 64 = ip ∧ D r (k+7) (fieldAt slot 672) 64 = D r k (bp-48) 64 := by
  have h0 := fieldNat (i := 648) slot (by decide)
  have t0 : Wrote r k root 0x2017d1 (fieldAt slot 648) (reg (stage r k) 14) :=
    wrote (by omega) (by decide) (by decide)
      (store64Step o h 0x4c (by decide) 6 (.base 3 (.d32 648)) (by decide) rfl rfl
        ElfExec.b2017ca (by change reg (stage r k) 3 + (648#32).signExtend 64 = _; rw [bx]; rfl)
        (fieldWr live slot 648 8 (by decide)) (by omega) (rangeSelf (by omega)))
  have fl0 : Flow r k (k+1) (ResetFields slot) := t0.flow.allow (by
    intro x hx; unfold RangeMask at hx; unfold ResetFields ProcRange; omega)
  have live1 := live.flow fl0
  have load : Changed r (k+1) root 0x2017d5 0 (D r (k+1) (bp-48) 64) :=
    Dispatch.load64Step o t0.dest 0x48 (by decide) 0 (.base 5 (.d8 0xd0)) (by decide) rfl rfl
      ElfExec.b2017d1 (by
        change reg (stage r (k+1)) 5 + (0xd0#8).signExtend 64 = _
        rw [t0.regs,rbp,BitVec.sub_eq_add_neg]; rfl) (fl0.cell saved).writable.toBacked
  have plainLoad : Flow r (k+1) (k+2) (ResetFields slot) := .plain load.still
  have h1 := fieldNat (i := 672) slot (by decide)
  have t1 : Wrote r (k+2) root 0x2017dc (fieldAt slot 672) (reg (stage r (k+2)) 0) :=
    wrote (by omega) (by decide) (by decide)
      (store64Step o load.dest 0x48 (by decide) 0 (.base 3 (.d32 672)) (by decide) rfl rfl
        ElfExec.b2017d5 (by change reg (stage r (k+2)) 3 + (672#32).signExtend 64 = _; rw [load.other 3 (by decide),t0.regs,bx]; rfl)
        (fieldWr (live1.flow plainLoad) slot 672 8 (by decide)) (by omega) (rangeSelf (by omega)))
  have fl1 : Flow r (k+2) (k+3) (ResetFields slot) := t1.flow.allow (by
    intro x hx; unfold RangeMask at hx; unfold ResetFields ProcRange; omega)
  have live2 := (live1.flow plainLoad).flow fl1
  have h2 := fieldNat (i := 656) slot (by decide)
  have t2 : Wrote r (k+3) root 0x2017e7 (fieldAt slot 656) 43#64 :=
    wrote (by omega) (by decide) (by decide)
      (store64Imm32Step o t1.dest 0x48 (by decide) (.base 3 (.d32 656)) (by decide) rfl rfl
        43 ElfExec.b2017dc (by change reg (stage r (k+3)) 3 + (656#32).signExtend 64 = _; rw [t1.regs,load.other 3 (by decide),t0.regs,bx]; rfl)
        (fieldWr live2 slot 656 8 (by decide)) (by omega) (rangeSelf (by omega)))
  have fl2 : Flow r (k+3) (k+4) (ResetFields slot) := t2.flow.allow (by
    intro x hx; unfold RangeMask at hx; unfold ResetFields ProcRange; omega)
  have live3 := live2.flow fl2
  have h3 := fieldNat (i := 680) slot (by decide)
  have t3 : Wrote r (k+4) root 0x2017f2 (fieldAt slot 680) 35#64 :=
    wrote (by omega) (by decide) (by decide)
      (store64Imm32Step o t2.dest 0x48 (by decide) (.base 3 (.d32 680)) (by decide) rfl rfl
        35 ElfExec.b2017e7 (by change reg (stage r (k+4)) 3 + (680#32).signExtend 64 = _; rw [t2.regs,t1.regs,load.other 3 (by decide),t0.regs,bx]; rfl)
        (fieldWr live3 slot 680 8 (by decide)) (by omega) (rangeSelf (by omega)))
  have fl3 : Flow r (k+4) (k+5) (ResetFields slot) := t3.flow.allow (by
    intro x hx; unfold RangeMask at hx; unfold ResetFields ProcRange; omega)
  have live4 := live3.flow fl3
  have h4 := fieldNat (i := 664) slot (by decide)
  have t4 : Wrote r (k+5) root 0x2017fd (fieldAt slot 664) 2#64 :=
    wrote (by omega) (by decide) (by decide)
      (store64Imm32Step o t3.dest 0x48 (by decide) (.base 3 (.d32 664)) (by decide) rfl rfl
        2 ElfExec.b2017f2 (by change reg (stage r (k+5)) 3 + (664#32).signExtend 64 = _; rw [t3.regs,t2.regs,t1.regs,load.other 3 (by decide),t0.regs,bx]; rfl)
        (fieldWr live4 slot 664 8 (by decide)) (by omega) (rangeSelf (by omega)))
  have fl4 : Flow r (k+5) (k+6) (ResetFields slot) := t4.flow.allow (by
    intro x hx; unfold RangeMask at hx; unfold ResetFields ProcRange; omega)
  have live5 := live4.flow fl4
  have h5 := fieldNat (i := 736) slot (by decide)
  have t5 : Wrote r (k+6) root 0x201808 (fieldAt slot 736) 0#64 :=
    wrote (by omega) (by decide) (by decide)
      (store64Imm32Step o t4.dest 0x48 (by decide) (.base 3 (.d32 736)) (by decide) rfl rfl
        0 ElfExec.b2017fd (by change reg (stage r (k+6)) 3 + (736#32).signExtend 64 = _; rw [t4.regs,t3.regs,t2.regs,t1.regs,load.other 3 (by decide),t0.regs,bx]; rfl)
        (fieldWr live5 slot 736 8 (by decide)) (by omega) (rangeSelf (by omega)))
  have fl5 : Flow r (k+6) (k+7) (ResetFields slot) := t5.flow.allow (by
    intro x hx; unfold RangeMask at hx; unfold ResetFields ProcRange; omega)
  refine ⟨t5.dest,?_,((fl0.trans plainLoad).trans (fl1.trans fl2)).trans
    (fl3.trans (fl4.trans fl5)),?_,?_⟩
  · intro j ne
    rw [t5.regs,t4.regs,t3.regs,t2.regs,t1.regs,load.other j ne,t0.regs]
  · have rest := (Flow.plain load.still).trans
      ((t1.flow.join t2.flow).join (t3.flow.join (t4.flow.join t5.flow)))
    refine (keepLoad rest _ _ (by omega) ?_).trans (t0.val.trans r14)
    intro x hx; unfold RangeMask at *; omega
  · have rest := (t2.flow.join t3.flow).join (t4.flow.join t5.flow)
    refine (keepLoad rest _ _ (by omega) ?_).trans (t1.val.trans (load.val.trans ?_))
    · intro x hx; unfold RangeMask at *; omega
    · apply keepLoad t0.flow _ _ saved.hi
      intro x hx
      have := saved.lo
      unfold RangeMask at *
      omega

private theorem inlineFX (o : Ordinary r) (h : Reached r k root 0x201808)
    (live : LiveTables (M r k)) (ptr : reg (stage r k) 4 = sp)
    (room : Space (M r k) sp 2) (bx : reg (stage r k) 3 = Roles.procAddr slot)
    (canon : LowSpan (M r k) 0x20c040 512) :
    ∃ l, Reached r l root 0x20181a ∧
      (∀ j, callee j → reg (stage r l) j = reg (stage r k) j) ∧
      Flow r k l (ByteWrites sp (Roles.procAddr slot) 512) ∧
      ∀ j < 512, memLoad (M r l) (Roles.procAddr slot + num j) 8 =
        memLoad (M r k) (0x20c040 + num j) 8 := by
  have t0 : Changed r k root 0x20180d 6 0x20c040 :=
    mov32Imm32Step o h 0xbe (by unfold MovImmOpcode; decide) 0x20c040 ElfExec.b201808
  have t1 : Changed r (k+1) root 0x201812 2 512 :=
    mov32Imm32Step o t0.dest 0xba (by unfold MovImmOpcode; decide) 512 ElfExec.b20180d
  have t2 : Changed r (k+2) root 0x201815 7 (reg (stage r (k+2)) 3) :=
    mov64RRStep o t1.dest 0x48 0xdf (by decide) rfl ElfExec.b201812
  have st := (t0.still.trans t1.still).trans t2.still
  have fl : Flow r k (k+3) (fun _ => False) := .plain st
  have arg : ByteArgs (M r k) true (Roles.procAddr slot) 0x20c040 512 :=
    ⟨fxSpan live slot,fun _ => canon,fun _ => .inr (by
      change 0x20c040+512 ≤ _; rw [procAddr_val]; omega),by intro h; contradiction,by decide,by decide⟩
  obtain ⟨l,d,keep,body,copy⟩ := callBytes o t2.dest
    (by rw [t2.other 4 (by decide),t1.other 4 (by decide),t0.other 4 (by decide),ptr])
    (flowSpace fl room) (arg.flow fl)
    (by rw [t2.val,t1.other 3 (by decide),t0.other 3 (by decide),bx])
    (by rw [t2.other 6 (by decide),t1.other 6 (by decide),t0.val])
    ((t2.other 2 (by decide)).trans t1.val) 0x5646 ElfExec.b201815 rfl (by decide)
  refine ⟨l,d,?_,(Flow.plain st).trans body,fun j hj => (copy j hj).trans
    (arg.read (sp := 0) (fl.allow fun _ => False.elim) hj)⟩
  intro j hc
  rw [keep j hc,t2.other j (by rintro rfl; exact (by decide : ¬callee 7) hc),
    t1.other j (by rintro rfl; exact (by decide : ¬callee 2) hc),
    t0.other j (by rintro rfl; exact (by decide : ¬callee 6) hc)]

private theorem delta20182c (o : Ordinary r) (h : Reached r k root 0x20182c) :
    Changed r k root 0x20182f 1 (reg (stage r k) 1 - reg (stage r k) 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x20182f
    (sub_r64_r64_effect_step 0x20182c 0x48 0xc1 (by decide) rfl)
    (sub_r64_r64_effect_exact 0x20182c 0x48 0xc1 (by decide) rfl) h.pc ElfExec.b20182c rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1, .flags, .rip]; simp; exact ne) rfl

private theorem slot201833 (o : Ordinary r) (h : Reached r k root 0x201833) :
    Changed r k root 0x201839 0 ((BitVec.ofInt 32 ((lo (stage r k) 1).toInt * (0xb823ee09#32).toInt)).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x201839
    (imul_r32_r32_imm32_effect_step 0x201833 0xc1 rfl 0xb823ee09)
    (imul_r32_r32_imm32_effect_exact 0x201833 0xc1 rfl 0xb823ee09) h.pc ElfExec.b201833 rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0, .flags, .rip]; simp; exact ne) rfl

private theorem inlineOwner (o : Ordinary r) (h : Reached r k root 0x201839)
    (live : LiveTables (M r k)) (ax : reg (stage r k) 0 = num slot.val) :
    ∃ l, Reached r l root 0x20184b ∧
      (∀ j, reg (stage r l) j = reg (stage r k) j) ∧
      Flow r k l (RangeMask 0x20d1f8 4) ∧
      ownerWord (M r l) = resetOwner (ownerWord (M r k)) slot := by
  obtain ⟨t,f⟩ := cmpGlobal (a := 0x20d1f8) o h 0xb9b9 ElfExec.b201839 rfl (live.backed (by decide) (by decide))
  have z : cc (stage r (k+1)) 5 = decide (ownerWord (M r k) ≠ slotWord slot) := by
    rw [cc,f,cmpDifferent,lo,ax]; rfl
  have b := cond8 o t.dest 5 10 _ z ElfExec.b20183f (by decide)
  have st := t.still.trans b.still
  have d := b.dest
  by_cases eq : ownerWord (M r k) = slotWord slot
  · rw [decide_eq_false (not_not_intro eq)] at d
    have w : Wrote r (k+2) root 0x20184b 0x20d1f8 (0xffffffff#32) :=
      wrote (by decide) (by decide) (by decide) (store32ImmStep (p := 0x201841) o d (.rip 0xb9ad)
        (by decide) rfl rfl 0xffffffff ElfExec.b201841 rfl
        ((live.flow (P := fun _ => False) (.plain st)).writable (by decide) (by decide)) (by decide)
        (rangeSelf (by decide)))
    refine ⟨k+3,w.dest,fun j => (w.regs j).trans ((b.regs j).trans (t.regs j)),(Flow.plain st).trans w.flow,?_⟩
    rw [resetOwner,ite_eq_left eq]; exact w.val
  · rw [decide_eq_true eq] at d
    refine ⟨k+2,d,fun j => (b.regs j).trans (t.regs j),.plain st,?_⟩
    rw [resetOwner,ite_eq_right eq]; exact stillMemLoadEq st 0x20d1f8 32 (by decide)

private theorem inlineControl (o : Ordinary r) (h : Reached r k root 0x20181a)
    (live : LiveTables (M r k)) (bx : reg (stage r k) 3 = Roles.procAddr slot) :
    ∃ l, Reached r l root (if currentWord (M r k) = slotWord slot then 0x201853 else 0x20185a) ∧
      (∀ j, j ≠ 0 → j ≠ 1 → reg (stage r l) j = reg (stage r k) j) ∧
      Flow r k l (ResetControlMask slot) := by
  have addr := fieldNat (i := 716) slot (by decide)
  have w : Wrote r k root 0x201824 (fieldAt slot 716) (1#32) :=
    wrote (by omega) (by decide) (by decide) (store32ImmStep o h (.base 3 (.d32 716)) (by decide)
      rfl rfl 1 ElfExec.b20181a (by change reg (stage r k) 3 + (716#32).signExtend 64 = _; rw [bx]; rfl)
      (fieldWr live slot 716 4 (by decide)) (by omega) (rangeSelf (by omega)))
  have a : Changed r (k+1) root 0x201829 0 0x20d210 :=
    mov32Imm32Step o w.dest 0xb8 (by unfold MovImmOpcode; decide) 0x20d210 ElfExec.b201824
  have mov : Changed r (k+2) root 0x20182c 1 (reg (stage r (k+2)) 3) :=
    mov64RRStep o a.dest 0x48 0xd9 (by decide) rfl ElfExec.b201829
  have b := delta20182c o mov.dest
  have c : Changed r (k+4) root 0x201833 1 (reg (stage r (k+4)) 1 >>> 4) :=
    (Trap.shr64Imm8Step o b.dest 0x48 0xe9 4 (by decide) rfl rfl ElfExec.b20182f).1
  have d := slot201833 o c.dest
  have ax : reg (stage r (k+6)) 0 = num slot.val := by
    rw [d.val,lo,c.val,b.val,mov.val,mov.other 0 (by decide),a.val,a.other 3 (by decide),w.regs,bx]
    exact Transfer.recover slot
  have st := ((a.still.trans mov.still).trans b.still).trans (c.still.trans d.still)
  have fl := w.flow.trans (.plain st)
  obtain ⟨l,next,keep,own,_⟩ := inlineOwner o d.dest (live.flow fl) ax
  have both : Flow r k l (ResetControlMask slot) := fl.join own
  obtain ⟨t,f⟩ := cmpGlobal (a := 0x20d1f0) o next 0xb99f ElfExec.b20184b rfl
    ((live.flow both).backed (by decide) (by decide))
  have cur : memLoad (M r l) 0x20d1f0 32 = currentWord (M r k) := by
    apply keepLoad both _ _ (by decide)
    intro x hx; unfold ResetControlMask RangeMask at *
    change 0x20d1f0 ≤ x.toNat ∧ x.toNat < 0x20d1f0+4 at hx
    change ¬ (_ ∨ (0x20d1f8 ≤ x.toNat ∧ x.toNat < 0x20d1f8+4)); omega
  have z : cc (stage r (l+1)) 5 = decide (currentWord (M r k) ≠ slotWord slot) := by
    rw [cc,f,cmpDifferent,lo,keep,ax,cur]; rfl
  have u := cond8 o t.dest 5 7 _ z ElfExec.b201851 (by decide)
  have tail := t.still.trans u.still
  refine ⟨l+2,?_,?_,both.trans (.plain tail)⟩
  · have pc := u.dest
    by_cases e : currentWord (M r k) = slotWord slot
    · rw [decide_eq_false (not_not_intro e)] at pc; rw [ite_eq_left e]; exact pc
    · rw [decide_eq_true e] at pc; rw [ite_eq_right e]; exact pc
  · intro j n0 n1
    rw [u.regs,t.regs,keep,d.other j n0,c.other j n1,b.other j n1,mov.other j n1,a.other j n0,w.regs]

private theorem inlineExit (o : Ordinary r) {active : Prop} [Decidable active]
    (access : active → Sched.Hardware r ∧ Sched.Bank r k)
    (h : Reached r k root (if active then 0x201853 else 0x20185a))
    (ptr : reg (stage r k) 4 = sp) (room : Space (M r k) sp 2) :
    ∃ l, Reached r l root 0x20185a ∧ R r l 4 = sp ∧ R r l 3 = R r k 3 ∧
      R r l 15 = R r k 15 ∧ Sched.Trail r k l (Sched.localStack sp) := by
  by_cases yes : active
  · obtain ⟨hw,bank⟩ := access yes
    rw [ite_eq_left yes] at h
    have t : Changed r k root 0x201855 7 0 := xor32SelfStep o h 0xff rfl rfl ElfExec.b201853
    have pre : Flow r k (k+1) (StackPart sp) := .plain t.still
    have cell := pre.cell room.fst
    have jump : Pushed r (k+1) root 0x2074fa (sp-8) 0x20185a :=
      call o t.dest (by rw [t.other 4 (by decide),ptr]) cell 0x5ca0 ElfExec.b201855 (by decide)
    have full := pre.trans (.push jump (sub8Bound cell))
    have top : Contains (M r (k+2)) (sp-8) 0x20185a := ⟨jump.keep cell,jump.top⟩
    have bound : sp.toNat ≤ 0x1600000 := by
      have := cell.hi
      rw [BitVec.toNat_sub,show (8 : Word).toNat = 8 from rfl] at this
      omega
    have here : Sched.Here r (k+2) root 0x2074fa :=
      ⟨jump.dest,keepBank bank full (by intro x hx; have := hx.2; omega)⟩
    obtain ⟨w,p,g,_⟩ := arch_set_user_segs o hw here jump.ptr top (by decide)
    refine ⟨k+2+15,w.atEnd.dest,p.trans (BitVec.sub_add_cancel _ _),?_,?_,?_⟩
    · exact (g 3 (by decide) (by decide) (by decide) (by decide)).trans
        ((jump.regs 3 (by decide)).trans (t.other 3 (by decide)))
    · exact (g 15 (by decide) (by decide) (by decide) (by decide)).trans
        ((jump.regs 15 (by decide)).trans (t.other 15 (by decide)))
    · exact (ElfExec.trailOfFlow full (fun _ x => x)).trans (w.trail.widen (fun _ => False.elim))
  rw [ite_eq_right yes] at h
  exact ⟨k,h,ptr,rfl,rfl,.refl⟩

def ResetAccess (r : KernelRun) (root : Word) :=
  ∀ {k sp bp info s}, Reached r k root 0x2017b4 → R r k 4 = sp → R r k 5 = bp →
    R r k 3 = Roles.procAddr s → R r k 15 = info →
    Space (M r k) sp 3 → Backed (M r k) info 8 → Backed (M r k) (bp-48) 8 →
    Sched.Hardware r ∧ LiveTables (M r k) ∧ Sched.Bank r k ∧ LowSpan (M r k) 0x20c040 512 ∧
    sp.toNat ≤ (bp-48).toNat ∧ 0x1200000 ≤ (bp-48).toNat ∧ (bp-48).toNat + 8 ≤ 0x1600000

theorem procResetRun (o : Ordinary r) (h : Reached r k root 0x2017b4)
    (ptr : R r k 4 = sp) (rbp : R r k 5 = bp) (bx : R r k 3 = Roles.procAddr s)
    (r15 : R r k 15 = info) (room : Space (M r k) sp 3) (src : Backed (M r k) info 8)
    (saved : Backed (M r k) (bp-48) 8) (live : LiveTables (M r k))
    (canon : LowSpan (M r k) 0x20c040 512)
    (above : sp.toNat ≤ (bp-48).toNat) (bot : 0x1200000 ≤ (bp-48).toNat)
    (top : (bp-48).toNat + 8 ≤ 0x1600000)
    (access : currentWord (M r k) = slotWord s → Sched.Hardware r ∧ Sched.Bank r k) :
    ∃ l, Reached r l root 0x20185a ∧ R r l 4 = sp ∧ R r l 3 = Roles.procAddr s ∧
      R r l 15 = info ∧ Sched.Trail r k l (fun y => Sched.localStack sp y ∨ ElfExec.resetChanges s y) ∧
      D r l (Sched.field s 648) 64 = D r k info 64 ∧
      D r l (Sched.field s 672) 64 = D r k (bp-48) 64 := by
  have slot : Cell (M r k) (bp-48) := ⟨bot,top,saved.live⟩
  have free := room.limit (depth := 2) (by decide)
  obtain ⟨t,d1,ip,g1,f1⟩ := inlineZero o h live ptr free bx r15 src
  have tf := tfBase_val s
  have addr := procAddr_val s
  have stack : D r t (bp-48) 64 = D r k (bp-48) 64 := by
    apply keepLoad f1 _ _ top
    intro x hx
    unfold RangeMask at hx
    unfold ByteWrites StackPart RangeMask
    omega
  obtain ⟨d2,g2,f2,rip,rsp⟩ := inlineFields o d1 (live.flow f1)
    ((g1 3 (by decide) (by decide)).trans bx) ip
    ((g1 5 (by decide) (by decide)).trans rbp) (f1.cell slot)
  have f12 := f1.join f2
  have regs (j : BitVec 5) (c : callee j) (ne : j ≠ 14) :
      reg (stage r (t+7)) j = reg (stage r k) j :=
    (g2 j (by rintro rfl; exact (by decide : ¬callee 0) c)).trans (g1 j c ne)
  obtain ⟨u,d3,g3,f3,_⟩ := inlineFX o d2 (live.flow f12)
    ((regs 4 (by decide) (by decide)).trans ptr) (flowSpace f12 free)
    ((regs 3 (by decide) (by decide)).trans bx) (canon.flow f12)
  obtain ⟨v,d4,g4,f4⟩ := inlineControl o d3 (live.flow (f12.join f3))
    ((g3 3 (by decide)).trans ((regs 3 (by decide) (by decide)).trans bx))
  have flag := fieldNat (i := 716) s (by decide)
  have n : (0x20d1f8 : Word).toNat = 0x20d1f8 := rfl
  have body : Flow r k v (ResetWrites sp s) := by
    apply (f12.join (f3.join f4)).allow
    intro x hx
    unfold ResetWrites ByteWrites ResetControlMask ResetFields StackPart ProcRange RangeMask at *
    omega
  have cur : currentWord (M r u) = currentWord (M r k) := by
    apply keepLoad (f12.join f3) _ _ (by decide)
    intro x hx
    change 0x20d1f0 ≤ x.toNat ∧ x.toNat < 0x20d1f0+4 at hx
    unfold ByteWrites ResetFields StackPart ProcRange RangeMask
    omega
  have canInstall (active : currentWord (M r u) = slotWord s) :
      Sched.Hardware r ∧ Sched.Bank r v := by
    obtain ⟨hw,bank⟩ := access (cur.symm.trans active)
    refine ⟨hw,keepBank bank body ?_⟩
    intro x hx
    unfold ResetWrites StackPart ProcRange at hx
    omega
  have same (j : BitVec 5) (c : callee j) (ne : j ≠ 14) :
      reg (stage r v) j = reg (stage r k) j :=
    (g4 j (by rintro rfl; exact (by decide : ¬callee 0) c)
      (by rintro rfl; exact (by decide : ¬callee 1) c)).trans ((g3 j c).trans (regs j c ne))
  obtain ⟨l,d,p,b,i,tr⟩ := inlineExit o canInstall d4
    ((same 4 (by decide) (by decide)).trans ptr) (flowSpace body free)
  have keep (off : Nat) (lo : 648 ≤ off) (hi : off ≤ 672) :
      D r l (fieldAt s off) 64 = D r (t+7) (fieldAt s off) 64 := by
    have := fieldNat (i := off) s (by omega)
    refine (tr.read _ _ (by omega) ?_).trans (keepLoad (f3.join f4) _ _ (by omega) ?_)
    · intro y hy
      unfold Sched.area at hy
      unfold Sched.localStack
      omega
    · intro x hx
      unfold RangeMask at hx
      unfold ByteWrites ResetControlMask StackPart RangeMask
      omega
  refine ⟨l,d,p,b.trans ((same 3 (by decide) (by decide)).trans bx),
    i.trans ((same 15 (by decide) (by decide)).trans r15),?_,
    ?_,?_⟩
  · refine (ElfExec.trailOfFlow body ?_).trans (tr.widen (fun _ => Or.inl))
    intro x hit
    unfold ResetWrites StackPart ProcRange at hit
    unfold Sched.localStack ElfExec.resetChanges ElfExec.procBytes
    omega
  · rw [(by decide +kernel : ∀ i, Sched.field i 648 = fieldAt i 648) s]
    exact (keep 648 (by decide) (by decide)).trans rip
  · rw [(by decide +kernel : ∀ i, Sched.field i 672 = fieldAt i 672) s]
    exact (keep 672 (by decide) (by decide)).trans (rsp.trans stack)

theorem procResetCb (o : Ordinary r) (a : ResetAccess r root) : ElfExec.ProcResetCb r root := by
  constructor
  intro k sp bp info s h ptr rbp bx r15 room src saved
  obtain ⟨hw,live,bank,canon,above,bot,top⟩ := a h ptr rbp bx r15 room src saved
  exact procResetRun o h ptr rbp bx r15 room src saved live canon above bot top (fun _ => ⟨hw,bank⟩)

end Reset

end JobChannel.HTTPS.Agent.Release

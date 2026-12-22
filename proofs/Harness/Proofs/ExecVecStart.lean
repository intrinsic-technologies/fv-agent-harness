import Harness.Proofs.ExecVecLoop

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

private theorem pad5 (o : Ordinary r) (h : Reached r k root 0x2019eb) :
    Retained r k root 0x2019f0 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,edge,e⟩ := plain h 0x2019f0
    (nop_m_effect_step 0x2019eb [] (by decide) (by decide) (.sib 0 (some 0) 0 (.d8 0)) (by decide) rfl rfl)
    (nop_m_effect_exact 0x2019eb [] (by decide) (by decide) (.sib 0 (some 0) 0 (.d8 0)) (by decide) rfl rfl)
    h.pc b2019eb rfl rfl
  exact Fetched.keep edge o
    (fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl)

private theorem pad8 (o : Ordinary r) (h : Reached r k root 0x201af8) :
    Retained r k root 0x201b00 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,edge,e⟩ := plain h 0x201b00
    (nop_m_effect_step 0x201af8 [] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0)) (by decide) rfl rfl)
    (nop_m_effect_exact 0x201af8 [] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0)) (by decide) rfl rfl)
    h.pc b201af8 rfl rfl
  exact Fetched.keep edge o
    (fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl)

theorem resetArgs (o : Ordinary r) (h : Reached r k root 0x2019bc)
    (live : LiveTables (M r k)) :
    Reached r (k+3) root 0x2019db ∧ Flow r k (k+3) (Foot sp) ∧
    (∀ i, reg (stage r (k+3)) i = reg (stage r k) i) ∧
    used r (k+3) = 0 ∧ memLoad (M r (k+3)) 0x210b10 32 = 0 ∧
    memLoad (M r (k+3)) 0x210b14 32 = 0 := by
  have x : Wrote r k root 0x2019c7 0x210b18 (0#64) :=
    wrote (by decide) (by decide) (by decide)
      (store64Imm32Step (a := 0x210b18) o h 0x48 (by decide) (.rip 0xf151) (by decide)
        rfl rfl 0 b2019bc rfl (live.writable (by decide) (by decide)) (by decide) (rangeSelf (by decide)))
  have y : Wrote r (k+1) root 0x2019d1 0x210b10 (0#32) :=
    wrote (by decide) (by decide) (by decide)
      (Dispatch.store32ImmStep (a := 0x210b10) o x.dest (.rip 0xf13f) (by decide)
        rfl rfl 0 b2019c7 rfl ((live.flow x.flow).writable (by decide) (by decide))
        (by decide) (rangeSelf (by decide)))
  have z : Wrote r (k+2) root 0x2019db 0x210b14 (0#32) :=
    wrote (by decide) (by decide) (by decide)
      (Dispatch.store32ImmStep (a := 0x210b14) o y.dest (.rip 0xf139) (by decide)
        rfl rfl 0 b2019d1 rfl (((live.flow x.flow).flow y.flow).writable (by decide) (by decide))
        (by decide) (rangeSelf (by decide)))
  refine ⟨z.dest,(x.flow.join (y.flow.join z.flow)).allow ?_,
    fun i => (z.regs i).trans ((y.regs i).trans (x.regs i)),?_,?_,z.val⟩
  · intro t hit
    right
    change (0x210b18 ≤ t.toNat ∧ t.toNat < 0x210b18 + 8) ∨
      (0x210b10 ≤ t.toNat ∧ t.toNat < 0x210b10 + 4) ∨
      (0x210b14 ≤ t.toNat ∧ t.toNat < 0x210b14 + 4) at hit
    omega
  · refine (sameUsed (y.flow.join z.flow) ?_).trans x.val
    intro t hit
    change (0x210b10 ≤ t.toNat ∧ t.toNat < 0x210b10 + 4) ∨
      (0x210b14 ≤ t.toNat ∧ t.toNat < 0x210b14 + 4) at hit
    omega
  · refine (keepLoad z.flow _ _ (by decide) ?_).trans y.val
    intro t ht hit
    change 0x210b10 ≤ t.toNat ∧ t.toNat < 0x210b10 + 4 at ht
    change 0x210b14 ≤ t.toNat ∧ t.toNat < 0x210b14 + 4 at hit
    omega

private theorem saveEnv (o : Ordinary r) (h : Reached r k root 0x2019de)
    (slot : Cell (M r k) (saved sp)) (bp : reg (stage r k) 5 = sp - 8) :
    Wrote r k root 0x2019e2 (saved sp) (reg (stage r k) 13) := by
  obtain ⟨d,mem,_,_,regs,fl⟩ := Trap.store64Step (dst := saved sp) o h 0x4c (by decide)
    (.base 5 (.d8 0xd0)) (by decide) rfl rfl 5 b2019de
    (by change reg (stage r k) 5 + (0xd0#8).signExtend 64 = _; rw [bp]; rfl)
    slot.writable slot.hi
  exact ⟨d,regs,fl,memLoad_after_store_self mem slot.hi (by decide) (by decide)⟩

private theorem argEntry (o : Ordinary r) (h : Reached r k root 0x2019bc)
    (a : Access r k root sp s base) (bp : reg (stage r k) 5 = sp - 8) :
    Flow r k (k+6) (ExecScratch (execBase sp)) ∧
    (∀ i, reg (stage r (k+6)) i = reg (stage r k) i) ∧
    Access r (k+6) root sp s base ∧ used r (k+6) = 0 ∧
    memLoad (M r (k+6)) (saved sp) 64 = reg (stage r k) 13 ∧
    (Reached r (k+6) root 0x201ae0 ∨ Reached r (k+6) root 0x2019e8) := by
  obtain ⟨d,f,regs,len,_,_⟩ := resetArgs (sp := sp) o h a.data
  obtain ⟨t,_,_⟩ := test64SelfStep o d 0x4d 0xe4 (by decide) rfl rfl b2019db
  have g := f.trans (.plain t.still)
  have z := saveEnv o t.dest (g.cell a.words.slot)
    ((t.regs 5).trans ((regs 5).trans bp))
  have b := cond32 o z.dest 4 0xf8 _ rfl b2019e2 (by decide)
  have hi := a.words.slot.hi
  have lo := a.words.slot.lo
  have lim := a.words.layout.2.2
  have slot : Flow r (k+4) (k+5) (ExecScratch (execBase sp)) := by
    apply z.flow.allow
    intro x hit
    left
    change (saved sp).toNat ≤ x.toNat ∧ x.toNat < (saved sp).toNat + 8 at hit
    unfold StackPart
    omega
  have all := ((a.words.scratch g).trans slot).trans (.plain b.still)
  refine ⟨all,fun i => (b.regs i).trans ((z.regs i).trans ((t.regs i).trans (regs i))),
    a.transport all ?_,?_,?_,?_⟩
  · unfold ExecScratch StackPart
    intros
    omega
  · rw [usedStill b.still,sameUsed z.flow (by intro x hx; right; have := hx.1; omega),usedStill t.still,len]
  · rw [stillMemLoadEq b.still _ _ hi,z.val,t.regs,regs]
  · have dest := b.dest
    split at dest
    · exact .inl dest
    · exact .inr dest

structure Finished (r : KernelRun) (k l : Nat) (root sp : Word) (s : Fin 16) (env : Bool) : Prop where
  flow : Flow r k l (ExecScratch (execBase sp))
  ptr : reg (stage r l) 4 = execSP sp
  bp : reg (stage r l) 5 = sp - 8
  bx : reg (stage r l) 3 = Roles.procAddr s
  fit : (used r l).toNat ≤ 4096
  result : Exit r l root env

theorem argvLinked (o : Ordinary r) (h : Reached r k root 0x2019bc)
    (ptr : reg (stage r k) 4 = execSP sp) (bp : reg (stage r k) 5 = sp - 8)
    (bx : reg (stage r k) 3 = Roles.procAddr s) (room : Space (M r k) (execSP sp) 12)
    (a : Access r k root sp s (reg (stage r k) 12)) :
    ∃ l, Finished r k l root sp s false ∧ reg (stage r l) 13 = reg (stage r k) 13 ∧
      memLoad (M r l) (saved sp) 64 = reg (stage r k) 13 := by
  obtain ⟨fl,regs,acc,len,savedPtr,empty|go⟩ := argEntry o h a bp
  · have x := xor32SelfRexStep o empty 0x45 0xff (by decide) rfl rfl b201ae0
    obtain ⟨t,z,_⟩ := test64SelfStep o x.dest 0x4d 0xff (by decide) rfl rfl b201ae3
    have zero : reg (stage r (k+7)) 15 = 0 := x.val
    have nz : cc (stage r (k+8)) 5 = false := by
      rw [cc,condHolds_5,←condHolds_4,←cc,z]
      change (!decide (reg (stage r (k+7)) 15 = 0)) = false
      rw [zero]; rfl
    have b := cond8 o t.dest 5 0xe6 false nz b201ae6 (by decide)
    have st := (x.still.trans t.still).trans b.still
    have same (i : BitVec 5) (ne : i ≠ 15) :=
      (b.regs i).trans ((t.regs i).trans ((x.other i ne).trans (regs i)))
    exact ⟨_,⟨fl.trans (.plain st),(same 4 (by decide)).trans ptr,(same 5 (by decide)).trans bp,
      (same 3 (by decide)).trans bx,by rw [usedStill st,len]; decide,.inr b.dest⟩,
      same 13 (by decide),(acc.words.savedEq (.plain st)).trans savedPtr⟩
  · have x := xor32SelfRexStep o go 0x45 0xf6 (by decide) rfl rfl b2019e8
    have t := pad5 o x.dest
    have st := x.still.trans t.still
    have g : Flow r (k+6) (k+8) (Foot sp) := .plain st
    have same (i : BitVec 5) (ne : i ≠ 14) := (t.regs i).trans ((x.other i ne).trans (regs i))
    have start : Ready r (k+8) root sp s (reg (stage r k) 12) false :=
      ⟨acc.move g,flowSpace g (flowSpace fl room),(same 4 (by decide)).trans ptr,
        (same 5 (by decide)).trans bp,(same 3 (by decide)).trans bx,same 12 (by decide),
        by rw [usedStill st,len]; decide⟩
    have src := same 13 (by decide)
    obtain ⟨l,loop,last,r13,ex⟩ := walk (n := 0) o t.dest start
      ((acc.words.savedEq g).trans (savedPtr.trans src.symm)) ((t.regs 14).trans x.val) (by decide)
    exact ⟨l,⟨fl.trans (acc.words.scratch (g.trans loop)),last.ptr,last.bp,last.bx,last.fit,ex⟩,
      r13.trans src,(acc.words.savedEq (g.trans loop)).trans savedPtr⟩

theorem argv (o : Ordinary r) (h : Reached r k root 0x2019bc)
    (ptr : reg (stage r k) 4 = execSP sp) (bp : reg (stage r k) 5 = sp - 8)
    (bx : reg (stage r k) 3 = Roles.procAddr s) (room : Space (M r k) (execSP sp) 12)
    (a : Access r k root sp s (reg (stage r k) 12)) :
    ∃ l, Finished r k l root sp s false := by
  obtain ⟨l,z,_⟩ := argvLinked o h ptr bp bx room a
  exact ⟨l,z⟩

theorem envp (o : Ordinary r) (h : Reached r k root 0x201ae8)
    (ptr : reg (stage r k) 4 = execSP sp) (bp : reg (stage r k) 5 = sp - 8)
    (bx : reg (stage r k) 3 = Roles.procAddr s) (room : Space (M r k) (execSP sp) 12)
    (a : Access r k root sp s (reg (stage r k) 13))
    (slot : memLoad (M r k) (saved sp) 64 = reg (stage r k) 13)
    (fit : (used r k).toNat ≤ 4096) :
    ∃ l, Finished r k l root sp s true := by
  obtain ⟨t,z,_⟩ := test64SelfStep o h 0x4d 0xed (by decide) rfl rfl b201ae8
  have b := cond32 o t.dest 4 0xe1 _ z b201aeb (by decide)
  have d := b.dest
  have pre := t.still.trans b.still
  have same (i : BitVec 5) := (b.regs i).trans (t.regs i)
  split at d
  · have x := xor32SelfRexStep o d 0x45 0xff (by decide) rfl rfl b201bd2
    obtain ⟨l,f,_,ex⟩ := checkResult (env := true) (sp := sp) o x.dest
    have g : Steps r k (k+3) sp := ((keep t).trans (keep b)).trans (put x (by decide))
    have all := g.trans f
    exact ⟨l,a.words.scratch all.flow,(all.regs 4 (by decide)).trans ptr,
      (all.regs 5 (by decide)).trans bp,(all.regs 3 (by decide)).trans bx,all.fit fit,ex⟩
  · have x := xor32SelfRexStep o d 0x45 0xf6 (by decide) rfl rfl b201af1
    have y : Changed r (k+3) root 0x201af8 12 (reg (stage r (k+3)) 5 + (0xb0#8).signExtend 64) :=
      lea64Step o x.dest 0x4c (by decide) 4 (.base 5 (.d8 0xb0)) (by decide) rfl rfl b201af4
    have u := pad8 o y.dest
    have st := (pre.trans x.still).trans (y.still.trans u.still)
    have f : Flow r k (k+5) (Foot sp) := .plain st
    have keepReg (i : BitVec 5) (n12 : i ≠ 12) (n14 : i ≠ 14) :=
      (u.regs i).trans ((y.other i n12).trans ((x.other i n14).trans (same i)))
    have start : Ready r (k+5) root sp s (reg (stage r k) 13) true := by
      refine ⟨a.move f,flowSpace f room,(keepReg 4 (by decide) (by decide)).trans ptr,
        (keepReg 5 (by decide) (by decide)).trans bp,(keepReg 3 (by decide) (by decide)).trans bx,
        ?_,by rw [usedStill st]; exact fit⟩
      change _ ∧ _
      refine ⟨?_,(a.words.savedEq f).trans slot⟩
      rw [u.regs,y.val,x.other 5 (by decide),same,bp]; rfl
    obtain ⟨l,loop,last,_,ex⟩ := walk (n := 0) o u.dest start
      ((a.words.savedEq f).trans (slot.trans (keepReg 13 (by decide) (by decide)).symm))
      ((u.regs 14).trans ((y.other 14 (by decide)).trans x.val)) (by decide)
    exact ⟨l,a.words.scratch (f.trans loop),last.ptr,last.bp,last.bx,last.fit,ex⟩

theorem pair (o : Ordinary r) (h : Reached r k root 0x2019bc)
    (ptr : reg (stage r k) 4 = execSP sp) (bp : reg (stage r k) 5 = sp - 8)
    (bx : reg (stage r k) 3 = Roles.procAddr s) (room : Space (M r k) (execSP sp) 12)
    (args : Access r k root sp s (reg (stage r k) 12))
    (envs : Access r k root sp s (reg (stage r k) 13)) :
    ∃ l, Finished r k l root sp s true := by
  obtain ⟨j,a,reg13,slot⟩ := argvLinked o h ptr bp bx room args
  rcases a.result with err | next
  · exact ⟨j,a.flow,a.ptr,a.bp,a.bx,a.fit,.inl err⟩
  have inputs : Access r j root sp s (reg (stage r j) 13) := by
    rw [reg13]
    apply envs.transport a.flow
    have lim := envs.words.layout.2.2
    have hi := envs.words.slot.hi
    unfold ExecScratch StackPart
    intros
    omega
  obtain ⟨l,b⟩ := envp o next a.ptr a.bp a.bx (flowSpace a.flow room) inputs
    (slot.trans reg13.symm) a.fit
  exact ⟨l,a.flow.trans b.flow,b.ptr,b.bp,b.bx,b.fit,b.result⟩

end JobChannel.HTTPS.Agent.Low.Channel.ExecVec

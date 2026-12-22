import Harness.Proofs.ExecVecPointer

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

private theorem addCount (o : Ordinary r) (h : Reached r k root p)
    (disp : BitVec 32) (bs : Slice p (0x44 :: 0x03 :: (AddrMode.rip disp).modrm 5 :: (AddrMode.rip disp).tail))
    (eq : p + 7 + disp.signExtend 64 = 0x210b10) (live : LiveTables (M r k)) :
    Changed r k root (p+7) 13 ((lo (stage r k) 13 + memLoad (M r k) 0x210b10 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd : Backed (M r k) (p + 7 + disp.signExtend 64) 4 := by
    rw [eq]; exact live.backed (by decide) (by decide)
  have b := rd.busData
  obtain ⟨t,step,e⟩ := plain h (p+7)
    (add_r32_m32_rex_effect_step_data p 0x44 (by decide) 5 (.rip disp) (by exact True.intro) rfl rfl)
    (add_r32_m32_rex_effect_exact_data p 0x44 (by decide) 5 (.rip disp) (by exact True.intro) rfl rfl)
    ⟨h.pc,b.limit,b⟩ bs rfl rfl
  have val : reg t 13 = (lo (stage r k) 13 +
      memLoad (stage r k).external (p + 7 + disp.signExtend 64) 32).setWidth 64 := e.writes
  rw [Backed.load (n := 32) b,stage_ram,eq] at val
  exact Fetched.change step o val fun i ne =>
    e.agrees.agree (.reg i) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

private theorem limit (o : Ordinary r) (h : Reached r k root p)
    (bs : Slice p [0x41,0x83,0xfd,0x1f]) :
    Retained r k root (p+4) ∧
      cc (stage r (k+1)) 6 = decide ((lo (stage r k) 13).toNat ≤ 31) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+4)
    (cmp_r32_imm8_rex_effect_step p 0x41 0xfd 0x1f (by decide) rfl rfl)
    (cmp_r32_imm8_rex_effect_exact p 0x41 0xfd 0x1f (by decide) rfl rfl) h.pc bs rfl rfl
  refine ⟨Fetched.keep step o (fun i => e.agrees.agree (.reg i) (by simp) rfl),?_⟩
  have z : flags (stage r (k+1)) = cmpSpec (lo (stage r k) 13) (31#32) := by
    rw [(Fetched.result step o).next o]; exact exactFlags e.flags
  rw [cc,z,condHolds_6,cmpSpec_ZF,Refine.cmpSpec_CF,Bool.eq_iff_iff]
  simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
  exact ⟨fun w => w.elim Nat.le_of_lt (fun e => e ▸ Nat.le_refl _),
    fun w => (Nat.lt_or_eq_of_le w).imp_right BitVec.eq_of_toNat_eq⟩

private theorem checkIndex (o : Ordinary r) (h : Reached r k root (pc env 0x201a29))
    (live : LiveTables (M r k)) :
    Steps r k (k+4) sp ∧
    (Reached r (k+4) root (pc env 0x201a3d) ∨
     (Reached r (k+4) root (pc env 0x201a4f) ∧ (lo (stage r (k+4)) 13).toNat ≤ 31)) := by
  have x : Changed r k root (pc env 0x201a30) 13 ((memLoad (M r k) 0x210b14 32).setWidth 64) := by
    cases env
    · exact ioLoad32 (a := 0x210b14) o h 0x44 (by decide) 5 (.rip 0xf0e4) (by decide)
        rfl rfl b201a29 rfl (live.backed (by decide) (by decide))
    · exact ioLoad32 (a := 0x210b14) o h 0x44 (by decide) 5 (.rip 0xefd4) (by decide)
        rfl rfl b201b39 rfl (live.backed (by decide) (by decide))
  have y : Changed r (k+1) root (pc env 0x201a37) 13
      ((lo (stage r (k+1)) 13 + memLoad (M r (k+1)) 0x210b10 32).setWidth 64) := by
    have data := live.flow (P := fun _ => False) (.plain x.still)
    cases env
    · exact addCount o x.dest 0xf0d9 b201a30 rfl data
    · exact addCount o x.dest 0xefc9 b201b40 rfl data
  have test : Retained r (k+2) root (pc env 0x201a3b) ∧
      cc (stage r (k+3)) 6 = decide ((lo (stage r (k+2)) 13).toNat ≤ 31) := by
    cases env
    · exact limit o y.dest b201a37
    · exact limit o y.dest b201b47
  obtain ⟨t,flag⟩ := test
  have b : Retained r (k+3) root (if decide ((lo (stage r (k+2)) 13).toNat ≤ 31)
      then pc env 0x201a4f else pc env 0x201a3d) := by
    cases env
    · exact cond8 o t.dest 6 0x12 _ flag b201a3b (by decide)
    · exact cond8 o t.dest 6 0x12 _ flag b201b4b (by decide)
  refine ⟨((put x (by decide)).trans (put y (by decide))).trans ((keep t).trans (keep b)),?_⟩
  have dst := b.dest
  by_cases ok : (lo (stage r (k+2)) 13).toNat ≤ 31
  · rw [decide_eq_true ok] at dst
    exact .inr ⟨dst,by rw [lo,b.regs,t.regs]; exact ok⟩
  rw [decide_eq_false ok] at dst
  exact .inl dst

private theorem fetchStatus (o : Ordinary r) (h : Reached r k root (ptrRet env)) :
    Steps r k (k+2) sp ∧ reg (stage r (k+2)) 13 = reg (stage r k) 13 ∧
    (Reached r (k+2) root (pc env 0x201a20) ∨ Reached r (k+2) root (if env then 0x201b19 else 0x201a0a)) := by
  obtain ⟨t,flag,_⟩ := test64SelfStep o h 0x48 0xc0 (by decide) rfl rfl
    (by cases env; exact b201a05; exact b201b14)
  have b : Retained r (k+1) root (if decide (reg (stage r k) 0 = 0)
      then pc env 0x201a20 else if env then 0x201b19 else 0x201a0a) := by
    cases env
    · exact cond8 o t.dest 4 0x16 _ flag b201a08 (by decide)
    · exact cond8 o t.dest 4 0x17 _ flag b201b17 (by decide)
  have d := b.dest
  refine ⟨(keep t).trans (keep b),(b.regs 13).trans (t.regs 13),?_⟩
  split at d
  · exact .inl d
  · exact .inr d

private theorem faultExit (o : Ordinary r)
    (h : Reached r k root (if env then 0x201b19 else 0x201a0a)) :
    Steps r k (k+3) sp ∧ reg (stage r (k+3)) 13 = reg (stage r k) 13 ∧
    Reached r (k+3) root (pc env 0x201aa4) ∧
    (reg (stage r (k+3)) 1).setWidth 8 = 0 ∧ reg (stage r (k+3)) 15 = RamfsPath.eft := by
  have x := Trap.mov64Imm32Step o h 0x49 0xc7 (by decide) rfl rfl 0xfffffff2
    (by cases env; exact b201a0a; exact b201b19)
  have y := xor32SelfStep o x.dest 0xc9 rfl rfl (by cases env; exact b201a11; exact b201b20)
  have z : Retained r (k+2) root (pc env 0x201aa4) := by
    cases env
    · exact jump32 o y.dest 0x8c b201a13 (by decide)
    · exact jump32 o y.dest 0x8d b201b22 (by decide)
  refine ⟨((put x (by decide)).trans (put y (by decide))).trans (keep z),
    (z.regs 13).trans ((y.other 13 (by decide)).trans (x.other 13 (by decide))),z.dest,?_,?_⟩
  · rw [z.regs]; exact congrArg (fun x : Word => x.setWidth 8) y.val
  · exact (z.regs 15).trans ((y.other 15 (by decide)).trans x.val)

private theorem readLocal (o : Ordinary r) (h : Reached r k root (pc env 0x201a20))
    (a : Ready r k root sp s base env) :
    Steps r k (k+3) sp ∧ reg (stage r (k+3)) 13 = reg (stage r k) 13 ∧
    (Reached r (k+3) root (pc env 0x201a48) ∨ Reached r (k+3) root (pc env 0x201a29)) := by
  have x := Trap.load64Step (src := target sp) o h 0x48 (by decide) (.base 5 (.d8 0xb0))
    (by decide) rfl rfl 2 (by cases env; exact b201a20; exact b201b30)
    (by change reg (stage r k) 5 + (0xb0#8).signExtend 64 = _; rw [a.bp]; rfl)
    a.words.word.writable.toBacked
  obtain ⟨t,flag,_⟩ := test64SelfStep o x.dest 0x48 0xd2 (by decide) rfl rfl
    (by cases env; exact b201a24; exact b201b34)
  have b : Retained r (k+2) root (if decide (reg (stage r (k+1)) 2 = 0)
      then pc env 0x201a48 else pc env 0x201a29) := by
    cases env
    · exact cond8 o t.dest 4 0x1f _ flag b201a27 (by decide)
    · exact cond8 o t.dest 4 0x1f _ flag b201b37 (by decide)
  have d := b.dest
  refine ⟨((put x (by decide)).trans (keep t)).trans (keep b),
    (b.regs 13).trans ((t.regs 13).trans (x.other 13 (by decide))),?_⟩
  split at d
  · exact .inl d
  · exact .inr d

private theorem nullExit (o : Ordinary r) (h : Reached r k root (pc env 0x201a48)) :
    Steps r k (k+3) sp ∧ reg (stage r (k+3)) 13 = reg (stage r k) 13 ∧
    Reached r (k+3) root (pc env 0x201aa4) ∧
    (reg (stage r (k+3)) 1).setWidth 8 = 0 ∧ reg (stage r (k+3)) 15 = 0 := by
  have x := xor32SelfStep o h 0xc9 rfl rfl (by cases env; exact b201a48; exact b201b58)
  have y := xor32SelfRexStep o x.dest 0x45 0xff (by decide) rfl rfl
    (by cases env; exact b201a4a; exact b201b5a)
  have z : Retained r (k+2) root (pc env 0x201aa4) := by
    cases env
    · exact jump8 o y.dest 0x55 b201a4d (by decide)
    · exact jump8 o y.dest 0x55 b201b5d (by decide)
  refine ⟨((put x (by decide)).trans (put y (by decide))).trans (keep z),
    (z.regs 13).trans ((y.other 13 (by decide)).trans (x.other 13 (by decide))),z.dest,?_,?_⟩
  · rw [z.regs,y.other 1 (by decide)]; exact congrArg (fun x : Word => x.setWidth 8) x.val
  · exact (z.regs 15).trans y.val

private theorem fullExit (o : Ordinary r) (h : Reached r k root (pc env 0x201a3d)) :
    Steps r k (k+3) sp ∧ Reached r (k+3) root (pc env 0x201aa0) ∧
    (reg (stage r (k+3)) 1).setWidth 8 = 0 ∧ reg (stage r (k+3)) 15 = RamfsPath.einval := by
  have x := Trap.mov64Imm32Step o h 0x49 0xc7 (by decide) rfl rfl 0xffffffea
    (by cases env; exact b201a3d; exact b201b4d)
  have y := xor32SelfStep o x.dest 0xc9 rfl rfl (by cases env; exact b201a44; exact b201b54)
  have z : Retained r (k+2) root (pc env 0x201aa0) := by
    cases env
    · exact jump8 o y.dest 0x58 b201a46 (by decide)
    · exact jump8 o y.dest 0x58 b201b56 (by decide)
  refine ⟨((put x (by decide)).trans (put y (by decide))).trans (keep z),z.dest,?_,?_⟩
  · rw [z.regs]; exact congrArg (fun x : Word => x.setWidth 8) y.val
  · exact (z.regs 15).trans ((y.other 15 (by decide)).trans x.val)

theorem restoreEnv (o : Ordinary r) (h : Reached r k root (pc env 0x201aa0))
    (a : Ready r k root sp s base env) :
    Changed r k root (pc env 0x201aa4) 13 (memLoad (M r k) (saved sp) 64) := by
  have x := Trap.load64Step (src := saved sp) o h 0x4c (by decide) (.base 5 (.d8 0xd0))
    (by decide) rfl rfl 5 (by cases env; exact b201aa0; exact b201bb0)
    (by change reg (stage r k) 5 + (0xd0#8).signExtend 64 = _; rw [a.bp]; rfl)
    a.words.slot.writable.toBacked
  cases env <;> exact x

theorem guardPointer (o : Ordinary r) (h : Reached r k root (ptrRet env))
    (a : Ready r k root sp s base env)
    (slot : memLoad (M r k) (saved sp) 64 = reg (stage r k) 13) :
    ∃ l, Steps r k l sp ∧
      ((Reached r l root (pc env 0x201aa4) ∧ (reg (stage r l) 1).setWidth 8 = 0 ∧
        reg (stage r l) 13 = reg (stage r k) 13) ∨
       (Reached r l root (pc env 0x201a4f) ∧ (lo (stage r l) 13).toNat ≤ 31)) := by
  obtain ⟨f,r13,good|bad⟩ := fetchStatus (sp := sp) o h
  · obtain ⟨g,r13g,stop|go⟩ := readLocal o good (a.move f)
    · obtain ⟨t,r13t,d,z,_⟩ := nullExit (sp := sp) o stop
      exact ⟨_,(f.trans g).trans t,.inl ⟨d,z,r13t.trans (r13g.trans r13)⟩⟩
    have fg := f.trans g
    obtain ⟨t,full|ok⟩ := checkIndex (sp := sp) o go (a.move fg).data
    · obtain ⟨u,d,z,_⟩ := fullExit (sp := sp) o full
      have all := (fg.trans t).trans u
      have x := restoreEnv o d (a.move all)
      exact ⟨_,all.trans (put x (by decide)),.inl ⟨x.dest,by rw [x.other 1 (by decide),z],
        x.val.trans ((a.words.savedEq all.flow).trans slot)⟩⟩
    exact ⟨_,fg.trans t,.inr ok⟩
  · obtain ⟨g,r13g,d,z,_⟩ := faultExit (env := env) (sp := sp) o bad
    exact ⟨_,f.trans g,.inl ⟨d,z,r13g.trans r13⟩⟩

end JobChannel.HTTPS.Agent.Low.Channel.ExecVec

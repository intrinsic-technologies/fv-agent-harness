import Harness.Proofs.ExecVecWrite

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

def testPC (env : Bool) : Word := if env then 0x201bd5 else 0x201ac0
def nextPC (env : Bool) : Word := if env then 0x201bde else 0x201ae8
def Exit (r : KernelRun) (l : Nat) (root : Word) (env : Bool) : Prop :=
  (Reached r l root 0x201ace ∧ reg (stage r l) 15 ≠ 0) ∨ Reached r l root (nextPC env)

theorem checkResult (o : Ordinary r) (h : Reached r k root (testPC env)) :
    ∃ l, Steps r k l sp ∧ reg (stage r l) 13 = reg (stage r k) 13 ∧ Exit r l root env := by
  obtain ⟨t,z,_⟩ := test64SelfStep o h 0x4d 0xff (by decide) rfl rfl
    (by cases env; exact b201ac0; exact b201bd5)
  have nz : cc (stage r (k+1)) 5 = !decide (reg (stage r k) 15 = 0) := by
    rw [cc,condHolds_5,←condHolds_4,←cc,z]
    rfl
  have b : Retained r (k+1) root (if !decide (reg (stage r k) 15 = 0) then 0x201ace
      else if env then 0x201bde else 0x201ac5) := by
    cases env
    · exact cond8 o t.dest 5 9 _ nz b201ac3 (by decide)
    · exact cond32 o t.dest 5 0xfffffef0 _ nz b201bd8 (by decide)
  have f : Steps r k (k+2) sp := (keep t).trans (keep b)
  have same := (b.regs 13).trans (t.regs 13)
  have dst := b.dest
  by_cases good : reg (stage r k) 15 = 0
  · rw [decide_eq_true good] at dst
    cases env
    · have jump := jump8 (p := 0x201ac5) o dst 0x21 b201ac5 (by decide)
      exact ⟨_,f.trans (keep jump),(jump.regs 13).trans same,.inr jump.dest⟩
    · exact ⟨_,f,same,.inr dst⟩
  · rw [decide_eq_false good] at dst
    exact ⟨_,f,same,.inl ⟨dst,by rw [b.regs,t.regs]; exact good⟩⟩

private theorem clTest (o : Ordinary r) (h : Reached r k root (pc env 0x201aa4)) :
    Steps r k (k+2) sp ∧ reg (stage r (k+2)) 13 = reg (stage r k) 13 ∧
    Reached r (k+2) root (if decide ((reg (stage r k) 1).setWidth 8 = 0)
      then testPC env else pc env 0x201aa8) := by
  obtain ⟨t,z⟩ := test8SelfStep o h 0xc9 rfl (by decide) (by decide) rfl
    (by cases env; exact b201aa4; exact b201bb4)
  have b : Retained r (k+1) root (if decide ((reg (stage r k) 1).setWidth 8 = 0)
      then testPC env else pc env 0x201aa8) := by
    cases env
    · exact cond8 o t.dest 4 0x18 _ z b201aa6 (by decide)
    · exact cond8 o t.dest 4 0x1d _ z b201bb6 (by decide)
  exact ⟨(keep t).trans (keep b),(b.regs 13).trans (t.regs 13),b.dest⟩

private theorem iteration (o : Ordinary r) (h : Reached r k root (first env))
    (a : Ready r k root sp s base env)
    (slot : memLoad (M r k) (saved sp) 64 = reg (stage r k) 13)
    (offset : reg (stage r k) 14 = num (n*8)) (bound : n < 32) :
    ∃ l, Steps r k l sp ∧ reg (stage r l) 13 = reg (stage r k) 13 ∧
      (Reached r l root (testPC env) ∨ Reached r l root (pc env 0x201aa8)) := by
  have vec : env = true → reg (stage r k) 13 = base := by
    intro en
    have src := a.source
    rw [ite_eq_left en] at src
    exact slot.symm.trans src.2
  obtain ⟨i,di,f,_,r13f⟩ := fetchPointer o h a vec offset bound
  obtain ⟨j,g,⟨stop,cl,r13g⟩|⟨go,ix⟩⟩ := guardPointer o di (a.move f)
    ((a.words.savedEq f.flow).trans (slot.trans r13f.symm))
  · obtain ⟨t,r13t,d⟩ := clTest (sp := sp) o stop
    rw [decide_eq_true cl] at d
    exact ⟨_,(f.trans g).trans t,r13t.trans (r13g.trans r13f),.inl d⟩
  have fg := f.trans g
  obtain ⟨u,b,atLoad,_⟩ := recordString o go (a.move fg) ix
  have all := fg.trans b
  have cur := a.move all
  have x := restoreEnv o atLoad cur
  obtain ⟨t,r13,d⟩ := clTest (sp := sp) o x.dest
  refine ⟨_,(all.trans (put x (by decide))).trans t,
    r13.trans (x.val.trans ((a.words.savedEq all.flow).trans slot)),?_⟩
  split at d
  · exact .inl d
  · exact .inr d

private theorem stepTest (o : Ordinary r) (h : Reached r k root (pc env 0x201aa8))
    (offset : reg (stage r k) 14 = num (n*8)) (bound : n < 32) :
    Still r k (k+3) ∧
    (∀ i, i ≠ 14 → reg (stage r (k+3)) i = reg (stage r k) i) ∧
    reg (stage r (k+3)) 14 = num ((n+1)*8) ∧
    Reached r (k+3) root (if decide (n+1 < 32) then first env else pc env 0x201ab9) := by
  have x : Changed r k root (pc env 0x201aac) 14 (reg (stage r k) 14 + 8) := by
    cases env
    · exact add64Imm8Step o h 0x49 0xc6 8 (by decide) rfl rfl b201aa8
    · exact add64Imm8Step o h 0x49 0xc6 8 (by decide) rfl rfl b201bb8
  have inc : reg (stage r (k+1)) 14 = num ((n+1)*8) := by
    rw [x.val,offset,show (8 : Word) = num 8 from rfl,num_add,show n*8+8 = (n+1)*8 by omega]
  obtain ⟨t,cmp⟩ := cmp64Imm32Step o x.dest 0x49 0xfe 0x100 (by decide) rfl rfl
    (by cases env; exact b201aac; exact b201bbc)
  have ne : cc (stage r (k+2)) 5 = decide (n+1 < 32) := by
    rw [cc,cmp,condHolds_5,cmpSpec_ZF,Bool.eq_iff_iff,Bool.not_eq_true',
      beq_eq_false_iff_ne,decide_eq_true_eq]
    change reg (stage r (k+1)) 14 ≠ 256 ↔ _
    rw [inc]
    have eq : num ((n+1)*8) = 256 ↔ (n+1)*8 = 256 := by
      constructor
      · intro same
        have this := congrArg BitVec.toNat same
        rw [num_small (by omega)] at this
        exact this
      · intro same; rw [same]; rfl
    rw [Ne,eq]
    omega
  have b : Retained r (k+2) root (if decide (n+1 < 32) then first env else pc env 0x201ab9) := by
    cases env
    · exact cond32 o t.dest 5 0xffffff37 _ ne b201ab3 (by decide)
    · exact cond32 o t.dest 5 0xffffff37 _ ne b201bc3 (by decide)
  exact ⟨(x.still.trans t.still).trans b.still,
    fun i hi => (b.regs i).trans ((t.regs i).trans (x.other i hi)),
    (b.regs 14).trans ((t.regs 14).trans inc),b.dest⟩

theorem Ready.bump (a : Ready r k root sp s base env) (t : Still r k l)
    (g : ∀ i, i ≠ 14 → reg (stage r l) i = reg (stage r k) i) :
    Ready r l root sp s base env := by
  have fl : Flow r k l (Foot sp) := .plain t
  refine ⟨a.toAccess.move fl,flowSpace fl a.room,(g 4 (by decide)).trans a.ptr,
    (g 5 (by decide)).trans a.bp,(g 3 (by decide)).trans a.bx,?_,by rw [usedStill t]; exact a.fit⟩
  rw [g 12 (by decide),a.words.savedEq fl]
  exact a.source

private theorem exhausted (o : Ordinary r) (h : Reached r k root (pc env 0x201ab9)) :
    ∃ l, Steps r k l sp ∧ reg (stage r l) 13 = reg (stage r k) 13 ∧
      Reached r l root (testPC env) ∧ reg (stage r l) 15 = RamfsPath.einval := by
  have x := Trap.mov64Imm32Step o h 0x49 0xc7 (by decide) rfl rfl 0xffffffea
    (by cases env; exact b201ab9; exact b201bc9)
  cases env
  · exact ⟨_,put x (by decide),x.other 13 (by decide),x.dest,x.val⟩
  · have b := jump8 o x.dest 3 b201bd0 (by decide)
    exact ⟨_,(put x (by decide)).trans (keep b),(b.regs 13).trans (x.other 13 (by decide)),
      b.dest,(b.regs 15).trans x.val⟩

theorem walk {k n : Nat} (o : Ordinary r) (h : Reached r k root (first env))
    (a : Ready r k root sp s base env)
    (slot : memLoad (M r k) (saved sp) 64 = reg (stage r k) 13)
    (offset : reg (stage r k) 14 = num (n*8)) (bound : n < 32) :
    ∃ l, Flow r k l (Foot sp) ∧ Ready r l root sp s base env ∧
      reg (stage r l) 13 = reg (stage r k) 13 ∧ Exit r l root env := by
  obtain ⟨i,f,r13,stop|go⟩ := iteration o h a slot offset bound
  · obtain ⟨l,z,rz,d⟩ := checkResult (sp := sp) o stop
    exact ⟨l,(f.trans z).flow,a.move (f.trans z),rz.trans r13,d⟩
  have off := (f.regs 14 (by decide)).trans offset
  obtain ⟨t,regs,bump,d⟩ := stepTest o go off bound
  have mid := (a.move f).bump t regs
  have fl := f.flow.trans (.plain t)
  have savedReg := (regs 13 (by decide)).trans r13
  by_cases again : n+1 < 32
  · rw [decide_eq_true again] at d
    obtain ⟨l,z,last,rz,e⟩ := walk (n := n+1) o d mid
      ((a.words.savedEq fl).trans (slot.trans savedReg.symm)) bump again
    exact ⟨l,fl.trans z,last,rz.trans savedReg,e⟩
  · rw [decide_eq_false again] at d
    obtain ⟨j,z,rz,endTest,_⟩ := exhausted (sp := sp) (env := env) o d
    obtain ⟨l,u,ru,e⟩ := checkResult (sp := sp) o endTest
    exact ⟨l,fl.trans (z.trans u).flow,mid.move (z.trans u),ru.trans (rz.trans savedReg),e⟩
termination_by 32 - n
decreasing_by omega

end JobChannel.HTTPS.Agent.Low.Channel.ExecVec

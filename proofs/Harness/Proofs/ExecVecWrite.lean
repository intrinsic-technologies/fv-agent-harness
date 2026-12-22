import Harness.Proofs.ExecVecString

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

def offsetAt (i : Word) := (i <<< 3) + 0x211b20
def countAt (env : Bool) : Word := if env then 0x210b14 else 0x210b10

private theorem offsetBounds (h : v.toNat ≤ 31) :
    0x211b20 ≤ (offsetAt v).toNat ∧ (offsetAt v).toNat+8 ≤ 0x211c20 := by
  have val : (v <<< 3).toNat = v.toNat*8 := by
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega)]
  rw [offsetAt,BitVec.toNat_add,val,show (0x211b20 : Word).toNat = 0x211b20 from rfl]
  omega

theorem writeOffset (o : Ordinary r) (h : Reached r k root (pc env 0x201a7c))
    (live : LiveTables (M r k)) (ix : (reg (stage r k) 2).toNat ≤ 31) :
    Wrote r k root (pc env 0x201a84) (offsetAt (reg (stage r k) 2)) (reg (stage r k) 1) := by
  have bd := offsetBounds ix
  obtain ⟨d,mem,_,_,regs,fl⟩ := Trap.store64Step (dst := offsetAt (reg (stage r k) 2))
    o h 0x48 (by decide) (.abs (some 2) 3 0x211b20) (by decide) rfl rfl 1
    (by cases env; exact b201a7c; exact b201b8c) rfl
    (live.writable (by omega) (by omega)) (by omega)
  exact ⟨by cases env <;> exact d,regs,fl,memLoad_after_store_self mem (by omega) (by decide) (by decide)⟩

theorem writeUsed (o : Ordinary r) (h : Reached r k root (pc env 0x201a8a))
    (live : LiveTables (M r k)) :
    Wrote r k root (pc env 0x201a91) 0x210b18 (reg (stage r k) 0) := by
  let disp : BitVec 32 := if env then 0xef77 else 0xf087
  obtain ⟨d,mem,_,_,regs,fl⟩ := Trap.store64Step (dst := 0x210b18) o h 0x48 (by decide)
    (.rip disp) (by exact True.intro) rfl rfl 0
    (by unfold disp; cases env; exact b201a8a; exact b201b9a)
    (by unfold disp; cases env <;> rfl) (live.writable (by decide) (by decide)) (by decide)
  refine ⟨?_,regs,fl,memLoad_after_store_self mem (by decide) (by decide) (by decide)⟩
  unfold disp at d
  cases env <;> exact d

theorem increment (o : Ordinary r) (h : Reached r k root (pc env 0x201a91))
    (live : LiveTables (M r k)) :
    Wrote r k root (pc env 0x201a97) (countAt env) (memLoad (M r k) (countAt env) 32 + 1) := by
  cases env
  · exact wrote (by decide) (by decide) (by decide)
      (incMem32Step (a := 0x210b10) o h (.rip 0xf079) (by decide) rfl rfl b201a91 rfl
        (live.writable (by decide) (by decide)) (by decide) (rangeSelf (by decide)))
  · exact wrote (by decide) (by decide) (by decide)
      (incMem32Step (a := 0x210b14) o h (.rip 0xef6d) (by decide) rfl rfl b201ba1 rfl
        (live.writable (by decide) (by decide)) (by decide) (rangeSelf (by decide)))

private theorem clOne (o : Ordinary r) (h : Reached r k root p) (bs : Slice p [0xb1,0x01]) :
    Changed r k root (p+2) 1 (mergeGPR 8 1 (reg (stage r k) 1)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h (p+2)
    (mov_r8_imm8_effect_step p 0xb1 (by decide) 1)
    (mov_r8_imm8_effect_exact p 0xb1 (by decide) 1) h.pc bs rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

private theorem storePosition (o : Ordinary r) (h : Reached r k root (pc env 0x201a72))
    (live : LiveTables (M r k)) (ix : (lo (stage r k) 13).toNat ≤ 31) :
    Steps r k (k+3) sp ∧ Reached r (k+3) root (pc env 0x201a84) ∧
    reg (stage r (k+3)) 1 = used r k ∧
    reg (stage r (k+3)) 0 = reg (stage r k) 0 := by
  have x : Changed r k root (pc env 0x201a79) 1 (used r k) := by
    have rd := live.backed (a := 0x210b18) (n := 8) (by decide) (by decide)
    cases env
    · exact Trap.load64Step o h 0x48 (by decide) (.rip 0xf09f) (by decide) rfl rfl 1 b201a72 rfl rd
    · exact Trap.load64Step o h 0x48 (by decide) (.rip 0xef8f) (by decide) rfl rfl 1 b201b82 rfl rd
  have y : Changed r (k+1) root (pc env 0x201a7c) 2 ((lo (stage r (k+1)) 13).setWidth 64) := by
    cases env
    · exact mov32RRRexStep o x.dest 0x44 0xea (by decide) rfl b201a79
    · exact mov32RRRexStep o x.dest 0x44 0xea (by decide) rfl b201b89
  have f : Steps r k (k+2) sp := (put x (by decide)).trans (put y (by decide))
  have bound : (reg (stage r (k+2)) 2).toNat ≤ 31 := by
    rw [y.val,BitVec.toNat_setWidth,lo,x.other 13 (by decide)]
    unfold lo at ix
    omega
  have z := writeOffset (k := k+2) o y.dest (live.flow f.flow) bound
  have bd := offsetBounds bound
  have len := sameUsed z.flow (by intro u hu; right; unfold RangeMask at hu; omega)
  refine ⟨f.trans ⟨z.flow.allow ?_,fun i _ => z.regs i,by rw [len]; exact id⟩,z.dest,?_,?_⟩
  · intro u hu; right; unfold RangeMask at hu; omega
  · rw [z.regs,y.other 1 (by decide),x.val]
  · rw [z.regs,y.other 0 (by decide),x.other 0 (by decide)]

private theorem update (o : Ordinary r) (h : Reached r k root (pc env 0x201a72))
    (live : LiveTables (M r k)) (ix : (lo (stage r k) 13).toNat ≤ 31)
    (size : (reg (stage r k) 0).toNat < 4096 - (used r k).toNat) :
    Steps r k (k+7) sp ∧ Reached r (k+7) root (pc env 0x201a97) ∧
    used r (k+7) = reg (stage r k) 0 + used r k + 1 := by
  obtain ⟨f,d,cx,ax⟩ := storePosition (sp := sp) o h live ix
  have x := VmClock.hugeAdd o d 0x48 0xc8 (by decide) rfl
    (by cases env; exact b201a84; exact b201b94)
  have y : Changed r (k+4) root (pc env 0x201a8a) 0 (reg (stage r (k+4)) 0 + 1) := by
    cases env
    · exact inc64Step o x.dest 0x48 0xc0 (by decide) rfl rfl b201a87
    · exact inc64Step o x.dest 0x48 0xc0 (by decide) rfl rfl b201b97
  have g := f.trans ((put x (by decide)).trans (put y (by decide)))
  have z := writeUsed o y.dest (live.flow g.flow)
  have u := increment o z.dest ((live.flow g.flow).flow z.flow)
  have prev : used r (k+7) = used r (k+6) := by
    apply sameUsed u.flow
    intro t ht
    left
    cases env
    · change 0x210b10 ≤ t.toNat ∧ t.toNat < 0x210b10 + 4 at ht; omega
    · change 0x210b14 ≤ t.toNat ∧ t.toNat < 0x210b14 + 4 at ht; omega
  have val : used r (k+7) = reg (stage r k) 0 + used r k + 1 := by
    rw [prev,used,z.val,y.val]
    have sum : reg (stage r (k+4)) 0 = reg (stage r (k+3)) 0 + reg (stage r (k+3)) 1 := x.val
    rw [sum,ax,cx]
  refine ⟨g.trans ⟨(z.flow.join u.flow).allow ?_,fun i _ => (u.regs i).trans (z.regs i),?_⟩,u.dest,val⟩
  · intro t ht
    right
    rcases ht with h1|h2
    · change 0x210b18 ≤ t.toNat ∧ t.toNat < 0x210b18 + 8 at h1; omega
    · cases env
      · change 0x210b10 ≤ t.toNat ∧ t.toNat < 0x210b10 + 4 at h2; omega
      · change 0x210b14 ≤ t.toNat ∧ t.toNat < 0x210b14 + 4 at h2; omega
  · intro _
    rw [val,BitVec.toNat_add,BitVec.toNat_add,show (1 : Word).toNat = 1 from rfl]
    omega

theorem recordString (o : Ordinary r) (h : Reached r k root (pc env 0x201a4f))
    (a : Ready r k root sp s base env) (ix : (lo (stage r k) 13).toNat ≤ 31) :
    ∃ l, Steps r k l sp ∧ Reached r l root (pc env 0x201aa0) ∧
      ((reg (stage r l) 1).setWidth 8 = 0 ∨ (reg (stage r l) 1).setWidth 8 = 1) := by
  obtain ⟨l,f,err|⟨ok,bound,size⟩⟩ := stringStatus o h a ix
  · have x := xor32SelfStep o err 0xc9 rfl rfl (by cases env; exact b201a9b; exact b201bab)
    have y : Changed r (l+1) root (pc env 0x201aa0) 15 (reg (stage r (l+1)) 0) := by
      cases env
      · exact mov64RRStep o x.dest 0x49 0xc7 (by decide) rfl b201a9d
      · exact mov64RRStep o x.dest 0x49 0xc7 (by decide) rfl b201bad
    refine ⟨l+2,f.trans ((put x (by decide)).trans (put y (by decide))),y.dest,.inl ?_⟩
    rw [y.other 1 (by decide)]; exact congrArg (fun v : Word => v.setWidth 8) x.val
  · obtain ⟨g,d,_⟩ := update (sp := sp) o ok (a.data.flow f.flow) bound size
    have x := clOne o d (by cases env; exact b201a97; exact b201ba7)
    have y : Retained r (l+8) root (pc env 0x201aa0) := by
      cases env
      · exact jump8 o x.dest 5 b201a99 (by decide)
      · exact jump8 o x.dest 5 b201ba9 (by decide)
    refine ⟨l+9,(f.trans g).trans ((put x (by decide)).trans (keep y)),y.dest,.inr ?_⟩
    rw [y.regs,x.val,Transfer.mergeLow8]

end JobChannel.HTTPS.Agent.Low.Channel.ExecVec

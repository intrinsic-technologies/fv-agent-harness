import Harness.Proofs.ExecVecGuard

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

private theorem subLength (o : Ordinary r) (h : Reached r k root p)
    (bs : Slice p [0x48,0x29,0xc1]) :
    Changed r k root (p+3) 1 (reg (stage r k) 1 - reg (stage r k) 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h (p+3)
    (sub_r64_r64_effect_step p 0x48 0xc1 (by decide) rfl)
    (sub_r64_r64_effect_exact p 0x48 0xc1 (by decide) rfl) h.pc bs rfl rfl
  exact Fetched.change step o e.writes fun i ne =>
    e.agrees.agree (.reg i) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem remaining (h : v.toNat ≤ 4096) : 4096 - v = num (4096 - v.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub,num_small (by omega),show (4096 : Word).toNat = 4096 from rfl]
  omega

private theorem stringArgs (o : Ordinary r) (h : Reached r k root (pc env 0x201a4f))
    (a : Ready r k root sp s base env) :
    Reached r (k+5) root (pc env 0x201a68) ∧ Steps r k (k+5) sp ∧
    used r (k+5) = used r k ∧
    reg (stage r (k+5)) 13 = reg (stage r k) 13 ∧
    reg (stage r (k+5)) 7 = Roles.procAddr s ∧
    reg (stage r (k+5)) 6 = used r k + 0x210b20 ∧
    reg (stage r (k+5)) 2 = reg (stage r k) 2 ∧
    reg (stage r (k+5)) 1 = num (4096 - (used r k).toNat) := by
  have x : Changed r k root (pc env 0x201a56) 0 (used r k) := by
    have rd := a.data.backed (a := 0x210b18) (n := 8) (by decide) (by decide)
    cases env
    · exact Trap.load64Step o h 0x48 (by decide) (.rip 0xf0c2) (by decide) rfl rfl 0 b201a4f rfl rd
    · exact Trap.load64Step o h 0x48 (by decide) (.rip 0xefb2) (by decide) rfl rfl 0 b201b5f rfl rd
  have y : Changed r (k+1) root (pc env 0x201a5d) 6 (reg (stage r (k+1)) 0 + 0x210b20) := by
    cases env
    · exact lea64Step o x.dest 0x48 (by decide) 6 (.base 0 (.d32 0x210b20)) (by decide) rfl rfl b201a56
    · exact lea64Step o x.dest 0x48 (by decide) 6 (.base 0 (.d32 0x210b20)) (by decide) rfl rfl b201b66
  have z : Changed r (k+2) root (pc env 0x201a62) 1 4096 := by
    cases env
    · exact mov32Imm32Step o y.dest 0xb9 (by unfold MovImmOpcode; decide) 4096 b201a5d
    · exact mov32Imm32Step o y.dest 0xb9 (by unfold MovImmOpcode; decide) 4096 b201b6d
  have sub := subLength o z.dest (by cases env; exact b201a62; exact b201b72)
  have di : Changed r (k+4) root (pc env 0x201a68) 7 (reg (stage r (k+4)) 3) := by
    cases env
    · exact mov64RRStep o sub.dest 0x48 0xdf (by decide) rfl b201a65
    · exact mov64RRStep o sub.dest 0x48 0xdf (by decide) rfl b201b75
  have f : Steps r k (k+4) sp := ((put x (by decide)).trans (put y (by decide))).trans
    ((put z (by decide)).trans (put sub (by decide)))
  have st := ((x.still.trans y.still).trans (z.still.trans sub.still)).trans di.still
  refine ⟨di.dest,f.trans (put di (by decide)),usedStill st,?_,
    di.val.trans ((f.regs 3 (by decide)).trans a.bx),?_,?_,?_⟩
  · rw [di.other 13 (by decide),sub.other 13 (by decide),z.other 13 (by decide),
      y.other 13 (by decide),x.other 13 (by decide)]
  · rw [di.other 6 (by decide),sub.other 6 (by decide),z.other 6 (by decide),y.val,x.val]
  · rw [di.other 2 (by decide),sub.other 2 (by decide),z.other 2 (by decide),
      y.other 2 (by decide),x.other 2 (by decide)]
  · rw [di.other 1 (by decide),sub.val,z.val,z.other 0 (by decide),y.other 0 (by decide),
      x.val,remaining a.fit]

private theorem stringArea {m : Ram} (h : v.toNat ≤ 4096) (live : LiveTables m) :
    RamfsPath.StringArea m (v + 0x210b20) (4096 - v.toNat) ∧
    (v + 0x210b20).toNat + (4096 - v.toNat) ≤ 0x211b20 := by
  have dst : (v + 0x210b20).toNat = v.toNat + 0x210b20 := by
    rw [BitVec.toNat_add,show (0x210b20 : Word).toNat = 0x210b20 from rfl,Nat.mod_eq_of_lt (by omega)]
  refine ⟨⟨by omega,by omega,?_⟩,by omega⟩
  intro i hi
  have eq := small_add (a := v + 0x210b20) (i := i) (by omega)
  exact live (v + 0x210b20 + BitVec.ofNat 64 i) (by omega) (by omega)

theorem validReply {m m' : Ram} {src dst : Word} {i : Nat} (bound : n ≤ 4096)
    (rep : RamfsPath.StringReply m m' s src dst n i v) (ok : v.msb = false) :
    v.toNat < n := by
  cases rep with
  | done lt _ _ _ => rw [num_small (by omega)]; exact lt
  | fault _ _ _ => exact False.elim ((by decide : RamfsPath.eft.msb ≠ false) ok)
  | exhausted _ => exact False.elim ((by decide : RamfsPath.einval.msb ≠ false) ok)

theorem invokeString (o : Ordinary r) (h : Reached r k root (pc env 0x201a4f))
    (a : Ready r k root sp s base env) :
    ∃ l, Reached r l root (pc env 0x201a6d) ∧ Steps r k l sp ∧
      reg (stage r l) 13 = reg (stage r k) 13 ∧ used r l = used r k ∧
      ((reg (stage r l) 0).msb = false → (reg (stage r l) 0).toNat < 4096 - (used r k).toNat) := by
  obtain ⟨d,f,len,r13,di,si,dx,cx⟩ := stringArgs o h a
  have t := a.move f
  have c : Pushed r (k+5) root 0x205db0 (execSP sp-8) (pc env 0x201a6d) := by
    cases env
    · exact call o d (by rw [t.ptr]) t.room.fst 0x4343 b201a68 (by decide)
    · exact call o d (by rw [t.ptr]) t.room.fst 0x4233 b201b78 (by decide)
  have fl := callFlow t.words c
  have inv : AtCall r (k+6) root 0x205db0 (pc env 0x201a6d) (execSP sp-8) (Roles.procAddr s)
      (used r k + 0x210b20) (reg (stage r k) 2) (num (4096 - (used r k).toNat)) :=
    ⟨c.dest,c.ptr,c.keep t.room.fst,c.top,(c.regs 7 (by decide)).trans di,
      (c.regs 6 (by decide)).trans si,(c.regs 2 (by decide)).trans dx,(c.regs 1 (by decide)).trans cx⟩
  have acc := t.toAccess.move fl
  obtain ⟨area,top⟩ := stringArea a.fit acc.data
  obtain ⟨l,count,bound,z,rep⟩ := RamfsPath.copy_str_from_user_area o inv (by cases env <;> decide)
    (flowSpace fl (t.room.rest.limit (by decide))) acc.map (acc.chars _ _ (by omega)) area
  have head : Flow r (k+5) (k+6) (StackPart (execSP sp)) := .push c (sub8Bound t.room.fst)
  have lo := area.lo
  have len' : used r l = used r (k+5) :=
    (sameUsed z.flow (by
      rintro x (stk|buf)
      · exact .inr (by have := stk.1; omega)
      · exact .inr (Nat.le_trans lo buf.1))).trans
      (sameUsed head (fun _ e => .inr (by have := e.1; omega)))
  have sub : Flow r (k+6) l (Foot sp) := by
    have lim := a.words.layout
    have deep := sub8Bound a.words.start
    apply z.flow.allow
    unfold Foot RamfsPath.StrMask StackPart RangeMask
    intros
    omega
  have regs := callRegs t.ptr c z
  exact ⟨l,z.dest,f.trans ⟨fl.trans sub,fun _ st => regs _ (stableCallee st),
    by rw [len']; exact id⟩,(regs 13 (by decide)).trans r13,len'.trans len,validReply (by omega) rep⟩

theorem stringStatus (o : Ordinary r) (h : Reached r k root (pc env 0x201a4f))
    (a : Ready r k root sp s base env) (ix : (lo (stage r k) 13).toNat ≤ 31) :
    ∃ l, Steps r k l sp ∧
      (Reached r l root (pc env 0x201a9b) ∨
       (Reached r l root (pc env 0x201a72) ∧ (lo (stage r l) 13).toNat ≤ 31 ∧
        (reg (stage r l) 0).toNat < 4096 - (used r l).toNat)) := by
  obtain ⟨l,d,f,r13,usedEq,ok⟩ := invokeString o h a
  obtain ⟨t,_,flag⟩ := test64SelfStep o d 0x48 0xc0 (by decide) rfl rfl
    (by cases env; exact b201a6d; exact b201b7d)
  have b : Retained r (l+1) root
      (if (reg (stage r l) 0).msb then pc env 0x201a9b else pc env 0x201a72) := by
    cases env
    · exact cond8 o t.dest 8 0x29 _ flag b201a70 (by decide)
    · exact cond8 o t.dest 8 0x29 _ flag b201b80 (by decide)
  refine ⟨l+2,f.trans ((keep t).trans (keep b)),?_⟩
  have e := b.dest
  cases sign : (reg (stage r l) 0).msb with
  | false =>
    rw [sign] at e
    refine .inr ⟨e,by rw [lo,b.regs,t.regs,r13]; exact ix,?_⟩
    rw [b.regs,t.regs,usedStill (t.still.trans b.still),usedEq]
    exact ok sign
  | true => rw [sign] at e; exact .inl e

end JobChannel.HTTPS.Agent.Low.Channel.ExecVec

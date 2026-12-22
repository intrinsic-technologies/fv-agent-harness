import Harness.Proofs.HybridFrame
import Harness.Proofs.HybridProbeOps
import Harness.Proofs.TransferRangeOps
import Harness.Proofs.Window.Software

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
variable {s t : Cpu} {root a x : BitVec 64} {m : Uart.Bus} {n : Nat}
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
variable {p q : Word} {r : KernelRun} {bs : List UInt8} {i : Nat}
open Device
variable {k : Nat} {v : BitVec n} {bus : Device.Bus}

open X86Proofs.VM Loop
namespace Transfer
open Startup Startup.Window
variable {u l j pos : Nat} {mem mem' : Ram} {buf : Word}
variable {who : Fin 16} {live : Present}

theorem greaterFlag (x y : Word) :
    condHolds 7 (cmpSpec x y) = decide (y.toNat < x.toNat) := by
  rw [condHolds_7,←condHolds_6,belowOrEqual,Bool.eq_iff_iff]
  simp

theorem limitsOf (sp : Span live buf.toNat n) (pos : 0 < n) :
    2^32 ≤ buf.toNat ∧ buf.toNat + n ≤ 0x104000000 := by
  have low := (sp 0 pos).1
  have hi := (sp (n-1) (by omega)).2.1
  unfold startVA extent at *
  omega

open HybridBytes
open JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart stackBelow)
open Pipes (Above Back Over)
open _root_.JobChannel.Harness (chunkMax)
variable {sp ret mode : Word}

theorem uaccess_ok_empty (o : Ordinary r)
    (a : AtCall r k root 0x205890 ret sp (Roles.procAddr who) buf (num 0) mode)
    (low : ret.toNat < 2^32) (space : Cell (r.state k).cpu.external (sp-8)) :
    Back r k (k+7) root ret sp ∧ reg (stage r (k+7)) 0 = 0 ∧ Flow r k (k+7) (StackPart sp) := by
  have store : Pushed r k root 0x205891 (sp-8) (reg (stage r k) 5) :=
    push o a.dest (by rw [a.ptr]) space 0x55 (by unfold PushOpcode; decide) b205890
  have m := op205891 o store.dest
  obtain ⟨t,z⟩ := op205894 o m.dest
  have j := cond8 o t.dest 4 0xe true
    (by rw [z,BitVec.and_self,m.other 2 (by decide),store.regs 2 (by decide),a.fromPtr]; rfl)
    b205897 (by decide)
  have x := op2058a7 o j.dest
  have s := ((changedLeaf m (by decide)).trans (retainedLeaf t)).trans (retainedLeaf j)
  exact leafBack o ⟨a.cell,a.top⟩ low store (s.trans (changedLeaf x (by decide)))
    x.dest x.val b2058a9 b2058aa

theorem num_ne_zero_of_pos (pos : 0 < n) (cap : n ≤ chunkMax) : (num n : Word) ≠ 0 := by
  intro e
  have h := congrArg BitVec.toNat e
  unfold chunkMax at cap
  rw [wordNat (by omega)] at h
  change n = 0 at h
  omega

theorem add_toNat_noWrap (cap : n ≤ chunkMax) (nw : buf.toNat + n < 2 ^ 64) :
    (num n + buf).toNat = (num n).toNat + buf.toNat ∧
    (num n + buf).toNat = buf.toNat + n := by
  unfold chunkMax at cap
  have hn : (num n).toNat = n := wordNat (by omega)
  rw [BitVec.toNat_add, hn, Nat.mod_eq_of_lt (by omega)]
  omega

theorem add_toNat_wrap (cap : n ≤ chunkMax) (ovf : 2 ^ 64 ≤ buf.toNat + n) :
    (num n + buf).toNat ≠ (num n).toNat + buf.toNat ∧
    (num n + buf).toNat ≤ 0x104000000 ∧
    buf >>> 32 ≠ 0 := by
  unfold chunkMax at cap
  have hn : (num n).toNat = n := wordNat (by omega)
  have hbuf : buf.toNat < 2 ^ 64 := buf.isLt
  have hsum : (num n + buf).toNat = buf.toNat + n - 2 ^ 64 := by
    rw [BitVec.toNat_add, hn]
    omega
  refine ⟨by omega, by omega, fun e => ?_⟩
  have h := congrArg BitVec.toNat e
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h
  change buf.toNat / 2 ^ 32 = 0 at h
  omega

theorem shr32_eq_zero_iff (v : Word) : v >>> 32 = 0 ↔ v.toNat < 2 ^ 32 := by
  rw [←BitVec.toNat_inj, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  change v.toNat / 2 ^ 32 = 0 ↔ v.toNat < 2 ^ 32
  omega

theorem checkBounds (o : Ordinary r)
    (a : AtCall r k root 0x205890 ret sp (Roles.procAddr who) buf (num n) mode)
    (space : Cell (r.state k).cpu.external (sp-8)) (pos : 0 < n) (cap : n ≤ chunkMax) :
    Pushed r k root 0x205891 (sp-8) (reg (stage r k) 5) ∧
    LeafSteps r (k+1) (k+6) ∧ Reached r (k+6) root 0x2058a3 ∧
    reg (stage r (k+6)) 7 = Roles.procAddr who ∧ reg (stage r (k+6)) 6 = buf ∧
    reg (stage r (k+6)) 2 = buf + num n ∧ reg (stage r (k+6)) 1 = mode ∧
    reg (stage r (k+6)) 0 = 0xfffffffffffffff2 ∧
    cc (stage r (k+6)) 3 = decide (buf.toNat+n < 2^64) := by
  have store : Pushed r k root 0x205891 (sp-8) (reg (stage r k) 5) :=
    push o a.dest (by rw [a.ptr]) space 0x55 (by unfold PushOpcode; decide) b205890
  have m := op205891 o store.dest
  obtain ⟨t,z⟩ := op205894 o m.dest
  have j := cond8 o t.dest 4 0xe false
    (by rw [z,BitVec.and_self,m.other 2 (by decide),store.regs 2 (by decide),
      a.fromPtr,decide_eq_false (num_ne_zero_of_pos pos cap)]) b205897 (by decide)
  have x := op205899 o j.dest
  obtain ⟨y,carry⟩ := op2058a0 o x.dest
  have s := ((changedLeaf m (by decide)).trans (retainedLeaf t)).trans (retainedLeaf j)
  have kept (i : BitVec 5) (n0 : i ≠ 0) (n4 : i ≠ 4) (n5 : i ≠ 5) :
      reg (stage r (k+5)) i = reg (stage r k) i :=
    (x.other i n0).trans ((j.regs i).trans ((t.regs i).trans
      ((m.other i n5).trans (store.regs i n4))))
  have dx := (kept 2 (by decide) (by decide) (by decide)).trans a.fromPtr
  have si := (kept 6 (by decide) (by decide) (by decide)).trans a.toPtr
  refine ⟨store,(s.trans (changedLeaf x (by decide))).trans (changedLeaf y (by decide)),
    y.dest,?_,(y.other 6 (by decide)).trans si,?_,?_,(y.other 0 (by decide)).trans x.val,?_⟩
  · rw [y.other 7 (by decide),kept 7 (by decide) (by decide) (by decide),a.process]
  · rw [y.val,dx,si,BitVec.add_comm]
  · rw [y.other 1 (by decide),kept 1 (by decide) (by decide) (by decide),a.count]
  · rw [cc,condHolds_3,←condHolds_2,←cc,carry,dx,si,Bool.eq_iff_iff]
    by_cases nw : buf.toNat + n < 2^64
    · rw [decide_eq_true nw,decide_eq_false (fun ne => ne (add_toNat_noWrap cap nw).1)]
      simp
    · rw [decide_eq_false nw,decide_eq_true (add_toNat_wrap cap (Nat.le_of_not_lt nw)).1]
      simp

theorem uaccessOkFaultWrap (o : Ordinary r)
    (a : AtCall r k root 0x205890 ret sp (Roles.procAddr who) buf (num n) mode)
    (low : ret.toNat < 2^32) (space : Cell (r.state k).cpu.external (sp-8))
    (pos : 0 < n) (cap : n ≤ chunkMax) (ovf : 2^64 ≤ buf.toNat+n) :
    Back r k (k+9) root ret sp ∧ reg (stage r (k+9)) 0 = 0xfffffffffffffff2 ∧
    Flow r k (k+9) (StackPart sp) := by
  obtain ⟨store,s,pc,_,_,_,_,ax,f⟩ := checkBounds o a space pos cap
  have j := cond8 o pc 3 6 false (f.trans (decide_eq_false (Nat.not_lt.mpr ovf))) b2058a3 (by decide)
  exact leafBack o ⟨a.cell,a.top⟩ low store (s.trans (retainedLeaf j))
    j.dest ((j.regs 0).trans ax) b2058a5 b2058a6

theorem probeTail (o : Ordinary r)
    (a : AtCall r k root 0x205890 ret sp (Roles.procAddr who) buf (num n) mode)
    (space : Cell (r.state k).cpu.external (sp-8)) (pos : 0 < n) (cap : n ≤ chunkMax)
    (nw : buf.toNat+n < 2^64) :
    let l := k+13
    Reached r l root 0x207d00 ∧ reg (stage r l) 4 = sp ∧
    Contains (r.state l).cpu.external sp ret ∧ Space (r.state l).cpu.external sp 1 ∧
    (reg (stage r l) 7).setWidth 32 = BitVec.ofNat 32 who.val ∧
    reg (stage r l) 6 = buf ∧ reg (stage r l) 2 = buf + num n ∧ reg (stage r l) 1 = mode ∧
    (∀ j, callee j → j ≠ 4 → reg (stage r l) j = reg (stage r k) j) ∧
    Above (r.state l).cpu.external (r.state k).cpu.external (sp+8) ∧
    Flow r k l (StackPart sp) := by
  obtain ⟨store,s,pc,di,si,dx,cx,_,f⟩ := checkBounds o a space pos cap
  have j := cond8 o pc 3 6 true (f.trans (decide_eq_true nw)) b2058a3 (by decide)
  have c := op2058ab o j.dest
  have d := op2058b0 o c.dest
  have e := op2058b3 o d.dest
  have m := op2058b7 o e.dest
  have body := ((((s.trans (retainedLeaf j)).trans (changedLeaf c (by decide))).trans
    (changedLeaf d (by decide))).trans (changedLeaf e (by decide))).trans (changedLeaf m (by decide))
  have rbp : Contains (r.state (k+11)).cpu.external (sp-8) (reg (stage r k) 5) :=
    Contains.move ⟨store.keep store.entry,store.top⟩ body.still.frame
  have back := pop o m.dest ((body.kept 4 (by decide) (by decide)).trans store.ptr) rbp
    0x5d (by unfold PopOpcode; decide) (by decide) b2058bd
  have t := jump32 o (p := 0x2058be) back.dest 0x243d b2058be (by decide)
  have fl := (Flow.push store (Nat.le_of_eq (stackBelow space))).trans
    (Flow.plain ((body.still.trans back.still).trans t.still))
  have above : Above (r.state (k+13)).cpu.external (r.state k).cpu.external sp :=
    fun x lo hi => fl.frame x (.inl hi) (fun h => Nat.not_lt.mpr lo h.2)
  have kept (i : BitVec 5) (n0 : i ≠ 0) (n7 : i ≠ 7) (n4 : i ≠ 4) (n5 : i ≠ 5) :
      reg (stage r (k+13)) i = reg (stage r (k+6)) i := by
    rw [t.regs i,back.regs i n5 n4,m.other i n7,e.other i n7,d.other i n7,c.other i n0,j.regs i]
  refine ⟨t.dest,(t.regs 4).trans (back.ptr.trans (BitVec.sub_add_cancel _ _)),
    Contains.above ⟨a.cell,a.top⟩ (Nat.le_refl _) above,⟨fl.cell space,True.intro⟩,?_,
    (kept 6 (by decide) (by decide) (by decide) (by decide)).trans si,
    (kept 2 (by decide) (by decide) (by decide) (by decide)).trans dx,
    (kept 1 (by decide) (by decide) (by decide) (by decide)).trans cx,?_,?_,fl⟩
  · rw [t.regs 7,back.regs 7 (by decide) (by decide),m.val,lo,e.val,d.val,c.val,
      c.other 7 (by decide),j.regs 7,di,recover]
    exact (congrArg (BitVec.setWidth 32) (slotNarrow who).symm).trans (trim32 _)
  · intro i saved ne
    rw [t.regs i]
    by_cases base : i = 5
    · subst i; exact back.val
    rw [back.regs i base ne,body.kept i saved base,store.regs i ne]
  · intro x lo hi
    rw [stepUp a.cell] at lo
    exact above x (by omega) hi

end Transfer
end JobChannel.HTTPS.Agent.Low

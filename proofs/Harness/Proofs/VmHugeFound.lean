import Harness.Proofs.VmHugeScanSpec
import Harness.Proofs.VmHugeMapCalls
import Harness.Proofs.VmMmapFrame
import Harness.Proofs.VmHugeFinish
import X86Proofs.Instructions.Neg.Generated.R.Triple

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
open Device Pipes Loop Sched SchedVendor X86Proofs.VM
variable {r : KernelRun} {k l n i : Nat} {p q sp ret root w a : Word} {slot : Fin 16}

namespace VmClock

structure HugeFound (r : KernelRun) (k l : Nat) (root : Word) (slot : Fin 16)
    (sp ret : Word) (i n : Nat) : Prop where
  fit : HugeFirstFit (M r k) slot i n
  walk : Walk r k l root 0x20ba1c (localStack sp)
  frame : MmapFrame r k l slot sp ret
  bx : R r l 3 = hugeVaAt (i+n)
  size : R r l 13 = num (0x200000*n)

structure HugeFirstMapping (r : KernelRun) (k l : Nat) (root : Word) (slot : Fin 16)
    (sp ret : Word) (i n : Nat) : Prop where
  fit : HugeFirstFit (M r k) slot i n
  returned : Returned r k l root ret sp (hugeVaAt i) (hugeVmMask slot sp i (i+n))
  alloc : ∃ u m, k ≤ u ∧ l = m+8 ∧ HugeMaps r u m root slot (down sp 88) i (i+n)

theorem hugeFoundNeg (o : Ordinary r) (h : Here r k root 0x20ba1c) :
    Put r k root 0x20ba1f 13 (-R r k 13) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,edge,e⟩ := plain h.dest 0x20ba1f
    (neg_r64_effect_step 0x20ba1c 0x49 0xdd (by decide) rfl rfl)
    (neg_r64_effect_exact 0x20ba1c 0x49 0xdd (by decide) rfl rfl)
    h.dest.pc bytes20ba1c rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

theorem hugeFoundAdd (o : Ordinary r) (h : Here r k root 0x20ba1f) :
    Put r k root 0x20ba22 13 (R r k 13 + R r k 3) ∧
    flags (stage r (k+1)) = (addSpec (R r k 13) (R r k 3)).2 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,edge,e⟩ := plain h.dest 0x20ba22
    (add_r64_r64_effect_step 0x20ba1f 0x49 0xdd (by decide) rfl)
    (add_r64_r64_effect_exact 0x20ba1f 0x49 0xdd (by decide) rfl)
    h.dest.pc bytes20ba1f rfl rfl
  refine ⟨put h.bank (Fetched.change edge o e.writes ?_),?_⟩
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl
  · rw [(Fetched.result edge o).next o]
    exact exactFlags e.flags

theorem hugeFoundInit (o : Ordinary r) (found : HugeFound r k l root slot sp ret i n) (pos : 0 < n) :
    Walk r k (l+5) root 0x20ba2a (localStack sp) ∧ MmapFrame r k (l+5) slot sp ret ∧
    R r (l+5) 12 = hugeVaAt i ∧ R r (l+5) 3 = hugeVaAt (i+n) ∧ R r (l+5) 13 = hugeVaAt i := by
  have a := hugeFoundNeg o found.walk.atEnd
  obtain ⟨b,hf⟩ := hugeFoundAdd o a.atEnd
  have start : R r (l+1) 13 + R r (l+1) 3 = hugeVaAt i := by
    rw [a.val,found.size,a.other 3 (by decide),found.bx]
    unfold num
    rw [←hugeVaStep i n,BitVec.add_comm (-_),BitVec.add_neg_eq_sub,BitVec.add_comm _ (hugeVaAt i),
      BitVec.add_sub_cancel]
  have bd := Nat.le_trans found.fit.hi (Hybrid.hugePages_le slot)
  have lt := (hugeVaOrder (show i ≤ 16384 from by omega) bd).mpr (show i < i+n from by omega)
  have carry : cc (stage r (l+2)) 3 = false := by
    rw [cc,hf,condHolds_3]
    change (!decide ((R r (l+1) 13 + R r (l+1) 3).toNat ≠
      (R r (l+1) 13).toNat + (R r (l+1) 3).toNat)) = false
    rw [start,a.other 3 (by decide),found.bx,decide_eq_true (by omega)]
    rfl
  have c : Keep r (l+2) root 0x20ba24 := keep b.atEnd.bank
    (cond8 o b.atEnd.dest 3 0x2a false carry bytes20ba22 (by decide))
  have d : Put r (l+3) root 0x20ba27 15 0 := put c.atEnd.bank
    (Channel.xor32SelfRexStep o c.atEnd.dest 0x45 0xff (by decide) rfl rfl bytes20ba24)
  have e : Put r (l+4) root 0x20ba2a 12 (R r (l+4) 13) := put d.atEnd.bank
    (Channel.mov64RRStep o d.atEnd.dest 0x4d 0xec (by decide) rfl bytes20ba27)
  have tr := (((a.trail.trans b.trail).trans c.trail).trans d.trail).trans e.trail
  have saved (x : BitVec 5) (n12 : x ≠ 12) (n13 : x ≠ 13) (n15 : x ≠ 15) : R r (l+5) x = R r l x := by
    rw [e.other x n12,d.other x n15,c.regs,b.other x n13,a.other x n13]
  have first : R r (l+4) 13 = hugeVaAt i := by rw [d.other 13 (by decide),c.regs,b.val,start]
  exact ⟨⟨e.atEnd,found.walk.trail.after tr⟩,
    found.frame.move tr (saved 4 (by decide) (by decide) (by decide)) (saved 5 (by decide) (by decide) (by decide)),
    e.val.trans first,(saved 3 (by decide) (by decide) (by decide)).trans found.bx,
    (e.other 13 (by decide)).trans first⟩

variable {u : Nat}

theorem hugeFoundLoop {l j : Nat} (o : Ordinary r) (h : Here r l root 0x20ba2a)
    (room : Room sp 168) (f : MmapFrame r u l slot sp ret)
    (data : HugeGrowData r k root slot i n) (maps : HugeMaps r k l root slot (down sp 88) i j)
    (cur : R r l 12 = hugeVaAt j) (last : R r l 3 = hugeVaAt n) (start : R r l 13 = hugeVaAt i)
    (ge : i ≤ j) (lt : j < n) :
    ∃ m, Here r m root 0x20ba75 ∧ MmapFrame r u m slot sp ret ∧
      HugeMaps r k m root slot (down sp 88) i n ∧ R r m 0 = hugeVaAt i := by
  have arg := f.arg o h bytes20ba2a
  have va : Put r (l+1) root 0x20ba31 6 (R r (l+1) 12) := put arg.atEnd.bank
    (Channel.mov64RRStep o arg.atEnd.dest 0x4c 0xe6 (by decide) rfl bytes20ba2e)
  rw [arg.other 12 (by decide),cur] at va
  obtain ⟨m,h0,run,fr,regs⟩ := hugeMmapCall (p := 0x20ba2a) (q := 0x20ba3b) o room f data maps ge lt arg va
    0xffffbefa bytes20ba31 (by decide) (by decide) bytes20ba36 (fun atBranch flag =>
      keep atBranch.bank (cond8 o atBranch.dest 5 0x24 false flag bytes20ba39 (by decide)))
  have a : Put r m root 0x20ba42 12 (R r m 12 + 0x200000) := put h0.bank
    (hugeAddImm o h0.dest 0x49 0xc4 0x200000 (by decide) rfl rfl bytes20ba3b)
  have b : Put r (m+1) root 0x20ba49 15 (R r (m+1) 15 + 0x200000) := put a.atEnd.bank
    (hugeAddImm o a.atEnd.dest 0x49 0xc7 0x200000 (by decide) rfl rfl bytes20ba42)
  obtain ⟨cmp,hf⟩ := Channel.cmp64RRStep o b.atEnd.dest 0x49 0xdc (by decide) rfl bytes20ba49
  have c : Keep r (m+2) root 0x20ba4c := keep b.atEnd.bank cmp
  have next : R r (m+2) 12 = hugeVaAt (j+1) := by
    rw [b.other 12 (by decide),a.val,regs 12 (by unfold callee; decide) (by decide),cur,hugeVaSucc]
  have bound : R r (m+2) 3 = hugeVaAt n := by
    rw [b.other 3 (by decide),a.other 3 (by decide),regs 3 (by unfold callee; decide) (by decide),last]
  have first : R r (m+2) 13 = hugeVaAt i := by
    rw [b.other 13 (by decide),a.other 13 (by decide),regs 13 (by unfold callee; decide) (by decide),start]
  have bd := Nat.le_trans data.bound (Hybrid.hugePages_le slot)
  have flag : cc (stage r (m+3)) 2 = decide (j+1 < n) := by
    change flags _ = cmpSpec (R r (m+2) 12) (R r (m+2) 3) at hf
    rw [cc,hf,next,bound,condHolds_2,Refine.cmpSpec_CF,Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
    exact hugeVaOrder (by omega) bd
  have tr := (a.trail.trans b.trail).trans c.trail
  have fr' := fr.move tr (by rw [c.regs,b.other 4 (by decide),a.other 4 (by decide)])
    (by rw [c.regs,b.other 5 (by decide),a.other 5 (by decide)])
  by_cases more : j+1 < n
  · have d : Keep r (m+3) root 0x20ba2a := keep c.atEnd.bank
      (cond8 o c.atEnd.dest 2 0xdc true (flag.trans (decide_eq_true more)) bytes20ba4c (by decide))
    exact hugeFoundLoop o d.atEnd room (fr'.move d.trail (d.regs 4) (d.regs 5)) data
      (run.post (tr.trans d.trail)) (by rw [d.regs,c.regs,next]) (by rw [d.regs,c.regs,bound])
      (by rw [d.regs,c.regs,first]) (by omega) more
  have d : Keep r (m+3) root 0x20ba4e := keep c.atEnd.bank
    (cond8 o c.atEnd.dest 2 0xdc false (flag.trans (decide_eq_false more)) bytes20ba4c (by decide))
  have e : Put r (m+4) root 0x20ba51 0 (R r (m+4) 13) := put d.atEnd.bank
    (Channel.mov64RRStep o d.atEnd.dest 0x4c 0xe8 (by decide) rfl bytes20ba4e)
  have g : Keep r (m+5) root 0x20ba75 := keep e.atEnd.bank
    (jump8 o e.atEnd.dest 0x22 bytes20ba51 (by decide))
  have post := (d.trail.trans e.trail).trans g.trail
  rw [show j+1 = n from by omega] at run
  exact ⟨_,g.atEnd,fr'.move post (by rw [g.regs,e.other 4 (by decide),d.regs])
    (by rw [g.regs,e.other 5 (by decide),d.regs]),run.post (tr.trans post),
    by rw [g.regs,e.val,d.regs,c.regs,first]⟩
termination_by n-j
decreasing_by omega

theorem hugeFoundMap (o : Ordinary r) (room : Room sp 168) (low : ret.toNat < 2^32)
    (found : HugeFound r k l root slot sp ret i n) (pos : 0 < n)
    (data : HugeGrowData r k root slot 0 (Hybrid.hugePages slot)) :
    ∃ m, HugeFirstMapping r k m root slot sp ret i n := by
  obtain ⟨a,f,cur,last,start⟩ := hugeFoundInit o found pos
  have hi := found.fit.hi
  have data' : HugeGrowData r k root slot i (i+n) :=
    ⟨hi,data.fixed,fun t _ lt => data.page t (Nat.zero_le _) (Nat.lt_of_lt_of_le lt hi)⟩
  have top := room.hi
  have alloc := data'.low a.trail (by omega)
  obtain ⟨m,t,fr,run,ax⟩ := hugeFoundLoop o a.atEnd room f alloc HugeMaps.start cur last start
    (Nat.le_refl _) (by omega)
  exact ⟨_,found.fit,hugeMapsFinish o t (room.weaken (by decide)) (a.trail.widen (fun _ e => .inl e))
    fr run low ax,_,m,a.trail.order,rfl,run⟩

end VmClock
end JobChannel.HTTPS.Agent.Low

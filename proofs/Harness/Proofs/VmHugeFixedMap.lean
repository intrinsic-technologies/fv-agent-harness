import Harness.Proofs.VmHugeFixedInit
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

open Kernel.Spec.PageTable
namespace VmClock

variable {j u m : Nat}

theorem hugeFixedLoop {l j : Nat} (o : Ordinary r) (h : Here r l root 0x20b970)
    (room : Room sp 168) (f : MmapFrame r u l slot sp ret)
    (data : HugeGrowData r k root slot i n) (maps : HugeMaps r k l root slot (down sp 88) i j)
    (cur : R r l 14 + R r l 12 = hugeVaAt j) (last : R r l 13 = hugeVaAt n) (start : R r l 14 = hugeVaAt i)
    (ge : i ≤ j) (lt : j < n) :
    ∃ m, Here r m root 0x20ba75 ∧ MmapFrame r u m slot sp ret ∧
      HugeMaps r k m root slot (down sp 88) i n ∧ R r m 0 = hugeVaAt i := by
  obtain ⟨m,h0,run,fr,regs⟩ := hugeFixedCall o h room f data maps ge lt cur
  have a : Put r m root 0x20b98a 0 (R r m 14 + (R r m 12 <<< 0) + 0) := put h0.bank
    (Channel.lea64Step o h0.dest 0x4b (by decide) 0 (.sib 14 (some 12) 0 .none) (by decide) rfl rfl bytes20b986)
  have b := op20b98a o a.atEnd
  have c : Put r (m+2) root 0x20b997 12 (R r (m+2) 12 + 0x200000) := put b.atEnd.bank
    (hugeAddImm o b.atEnd.dest 0x49 0xc4 0x200000 (by decide) rfl rfl bytes20b990)
  obtain ⟨cmp,hf⟩ := Channel.cmp64RRStep o c.atEnd.dest 0x4c 0xe8 (by decide) rfl bytes20b997
  have d : Keep r (m+3) root 0x20b99a := keep c.atEnd.bank cmp
  have same (x : BitVec 5) (hx : callee x) (ne : x ≠ 4) (nz : x ≠ 0) :
      R r (m+2) x = R r l x := by rw [b.other x nz,a.other x nz,regs x hx ne]
  have next : R r (m+3) 0 = hugeVaAt (j+1) := by
    rw [c.other 0 (by decide),b.val,a.val,BitVec.shiftLeft_zero,
      show ∀ w : Word, w + 0 = w from fun w => BitVec.add_zero w,
      regs 14 (by unfold callee; decide) (by decide),regs 12 (by unfold callee; decide) (by decide),
      cur,hugeVaSucc]
  have bound : R r (m+3) 13 = hugeVaAt n := by
    rw [c.other 13 (by decide),same 13 (by unfold callee; decide) (by decide) (by decide),last]
  have first : R r (m+3) 14 = hugeVaAt i := by
    rw [c.other 14 (by decide),same 14 (by unfold callee; decide) (by decide) (by decide),start]
  have bd := Nat.le_trans data.bound (Hybrid.hugePages_le slot)
  have flag : cc (stage r (m+4)) 2 = decide (j+1 < n) := by
    change flags _ = cmpSpec (R r (m+3) 0) (R r (m+3) 13) at hf
    rw [cc,hf,next,bound,condHolds_2,Refine.cmpSpec_CF,
      Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq,hugeVaOrder (by omega) bd]
  have mid := ((a.trail.trans b.trail).trans c.trail).trans d.trail
  have fr' := fr.move mid (by rw [d.regs,c.other 4 (by decide),b.other 4 (by decide),a.other 4 (by decide)])
    (by rw [d.regs,c.other 5 (by decide),b.other 5 (by decide),a.other 5 (by decide)])
  by_cases more : j+1 < n
  · have e : Keep r (m+4) root 0x20b970 := keep d.atEnd.bank
      (cond8 o d.atEnd.dest 2 0xd4 true (flag.trans (decide_eq_true more)) bytes20b99a (by decide))
    have step : R r (m+5) 14 + R r (m+5) 12 = hugeVaAt (j+1) := by
      rw [e.regs,e.regs,d.regs,d.regs,c.other 14 (by decide),c.val,
        same 14 (by unfold callee; decide) (by decide) (by decide),
        same 12 (by unfold callee; decide) (by decide) (by decide),←BitVec.add_assoc,cur,hugeVaSucc]
    exact hugeFixedLoop o e.atEnd room (fr'.move e.trail (e.regs 4) (e.regs 5)) data
      (run.post (mid.trans e.trail)) step (by rw [e.regs,d.regs,bound])
      (by rw [e.regs,d.regs,first]) (by omega) more
  have e : Keep r (m+4) root 0x20b99c := keep d.atEnd.bank
    (cond8 o d.atEnd.dest 2 0xd4 false (flag.trans (decide_eq_false more)) bytes20b99a (by decide))
  have g : Put r (m+5) root 0x20b99f 0 (R r (m+5) 14) :=
    put e.atEnd.bank (Channel.mov64RRStep o e.atEnd.dest 0x4c 0xf0 (by decide) rfl bytes20b99c)
  have t : Keep r (m+6) root 0x20ba75 := keep g.atEnd.bank (jump32 o g.atEnd.dest 0xd1 bytes20b99f (by decide))
  have post := (e.trail.trans g.trail).trans t.trail
  rw [show j+1 = n from by omega] at run
  exact ⟨_,t.atEnd,fr'.move post (by rw [t.regs,g.other 4 (by decide),e.regs])
    (by rw [t.regs,g.other 5 (by decide),e.regs]),
    run.post (mid.trans post),by rw [t.regs,g.val,e.regs,d.regs,first]⟩
termination_by n-j
decreasing_by omega

structure HugeRemapped (r : KernelRun) (k l : Nat) (root : Word) (s : Fin 16) (sp ret : Word)
    (i n : Nat) : Prop where
  returned : Returned r k l (afterRoot (M r k) s root) ret sp (hugeVaAt i) (hugeVmMask s sp i (i+n))
  phases : ∃ u m, k ≤ u ∧ l = m+8 ∧ HugeUnmapResult r k u s i n ∧
    HugeMaps r u m (afterRoot (M r k) s root) s (down sp 88) i (i+n)

theorem hugeFixedMap (o : Ordinary r) (hw : ReloadReady r) (base : IsRoot root)
    (h : Here r l root 0x20b94b) (room : Room sp 168) (low : ret.toNat < 2^32)
    (tr : Trail r k l (localStack sp)) (f : MmapFrame r k l slot sp ret)
    (si : R r l 14 = hugeVaAt i) (size : R r l 13 = num (0x200000*n))
    (pos : 0 < n) (data : HugeFixedData r k root slot i n) :
    ∃ m, HugeRemapped r k m root slot sp ret i n := by
  obtain ⟨u,a,fr,first,sz,reset,alloc⟩ := hugeFixedReset o hw base h (room.weaken (by decide))
    tr f si size pos data
  obtain ⟨b,fr',cur,last,start⟩ := hugeFixedInit o a.atEnd fr first sz pos
    (Nat.le_trans alloc.bound (Hybrid.hugePages_le slot))
  obtain ⟨m,t,finish,maps,ax⟩ := hugeFixedLoop o b.atEnd room fr' alloc (HugeMaps.start.post b.trail)
    (by rw [cur,start]; exact BitVec.add_zero _) last start (Nat.le_refl _) (by omega)
  exact ⟨_,hugeMapsFinish o t (room.weaken (by decide)) (a.trail.widen (hugeResetMask pos slot sp))
    finish maps low ax,u,m,a.trail.order,rfl,reset,maps⟩

end VmClock
open VmClock

theorem sys_mmap_huge_fixed (o : Ordinary r) (hw : ReloadReady r) (base : IsRoot root)
    (a : AnonArgs r k l root 0x20b910 slot sp ret) (room : Room sp 168)
    (low : ret.toNat < 2^32) (nz : R r k 2 ≠ 0) (lo : hugeVaBase ≤ (R r k 6).toNat)
    (endVA : R r l 15 = num (hugeBytes slot) + 0x200000000)
    (data : hugeRange slot (R r k 6) (R r k 2) →
      HugeFixedData r k root slot (hugeIndex (R r k 6)) (hugeCount (R r k 2))) :
    ∃ m, if hugeRange slot (R r k 6) (R r k 2) then
        HugeRemapped r k m root slot sp ret (hugeIndex (R r k 6)) (hugeCount (R r k 2))
      else Returned r k m root ret sp (hugeFixedError (R r k 6)) (localStack sp) := by
  rcases hugeFixedCheck o a low nz lo endVA with ⟨bad,m,t⟩|⟨good,c,fr,va,len,pos⟩
  · exact ⟨m,by rw [ite_eq_right bad]; exact t⟩
  obtain ⟨m,run⟩ := hugeFixedMap o hw base c.atEnd room low c.trail fr va len pos (data good)
  exact ⟨m,by rw [ite_eq_left good]; exact run⟩

end JobChannel.HTTPS.Agent.Low

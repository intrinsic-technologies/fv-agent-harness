import Harness.Proofs.VmMmapCall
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

variable {j u m : Nat}

theorem fixedInit (o : Ordinary r) (h : Here r k root 0x20b7b3)
    (f : MmapFrame r u k slot sp ret) (first : R r k 14 = vaAt i)
    (size : R r k 13 = num (4096*n)) (pos : 0 < n) (bd : i+n ≤ 16384) :
    Walk r k (k+5) root 0x20b7d0 noWrite ∧ MmapFrame r u (k+5) slot sp ret ∧
    R r (k+5) 3 = vaAt i ∧ R r (k+5) 13 = vaAt (i+n) ∧ R r (k+5) 14 = vaAt i := by
  have a : Put r k root 0x20b7b6 13 (R r k 13 + R r k 14) := put h.bank
    (hugeAdd o h.dest 0x4d 0xf5 (by decide) rfl bytes20b7b3)
  obtain ⟨cmp,hf⟩ := Channel.cmp64RRStep o a.atEnd.dest 0x4d 0xf5 (by decide) rfl bytes20b7b6
  have b : Keep r (k+1) root 0x20b7b9 := keep a.atEnd.bank cmp
  have last : R r (k+1) 13 = vaAt (i+n) := by rw [a.val,size,first,vaSum]
  have start : R r (k+1) 14 = vaAt i := (a.other 14 (by decide)).trans first
  have flag : cc (stage r (k+2)) 6 = false := by
    change flags _ = cmpSpec (R r (k+1) 13) (R r (k+1) 14) at hf
    rw [cc,hf,last,start,belowOrEqual,vaNat _ bd,vaNat _ (by omega)]
    exact decide_eq_false (by omega)
  have c : Keep r (k+2) root 0x20b7bf := keep b.atEnd.bank
    (cond32 o b.atEnd.dest 6 0x1dd false flag bytes20b7b9 (by decide))
  have d : Put r (k+3) root 0x20b7c2 3 (R r (k+3) 14) := put c.atEnd.bank
    (Channel.mov64RRStep o c.atEnd.dest 0x4c 0xf3 (by decide) rfl bytes20b7bf)
  have e := fixedNop o d.atEnd
  have tr := (((a.trail.trans b.trail).trans c.trail).trans d.trail).trans e.trail
  exact ⟨⟨e.atEnd,tr⟩,f.move tr (by rw [e.regs,d.other 4 (by decide),c.regs,b.regs,a.other 4 (by decide)])
    (by rw [e.regs,d.other 5 (by decide),c.regs,b.regs,a.other 5 (by decide)]),
    by rw [e.regs,d.val,c.regs,b.regs,start],by rw [e.regs,d.other 13 (by decide),c.regs,b.regs,last],
    by rw [e.regs,d.other 14 (by decide),c.regs,b.regs,start]⟩

theorem fixedLoop {l j : Nat} (o : Ordinary r) (h : Here r l root 0x20b7d0)
    (room : Room sp 152) (f : MmapFrame r u l slot sp ret)
    (data : GrowData r k root slot i n) (maps : Maps r k l root slot (down sp 88) i j)
    (cur : R r l 3 = vaAt j) (last : R r l 13 = vaAt n) (start : R r l 14 = vaAt i)
    (ge : i ≤ j) (lt : j < n) :
    ∃ m, Here r m root 0x20ba75 ∧ MmapFrame r u m slot sp ret ∧
      Maps r k m root slot (down sp 88) i n ∧ R r m 0 = vaAt i := by
  have arg := f.arg o h bytes20b7d0
  have va : Put r (l+1) root 0x20b7d7 6 (R r (l+1) 3) := put arg.atEnd.bank
    (Channel.mov64RRStep o arg.atEnd.dest 0x48 0xde (by decide) rfl bytes20b7d4)
  rw [arg.other 3 (by decide),cur] at va
  obtain ⟨m,h0,run,fr,regs⟩ := mmapCall (p := 0x20b7d0) (q := 0x20b7e5) o room f data maps ge lt arg va
    0xffff9c04 bytes20b7d7 (by decide) (by decide) bytes20b7dc (fun atBranch flag =>
      keep atBranch.bank (cond32 o atBranch.dest 5 0x289 false flag bytes20b7df (by decide)))
  have a : Put r m root 0x20b7ec 3 (R r m 3 + 4096) := put h0.bank
    (hugeAddImm o h0.dest 0x48 0xc3 4096 (by decide) rfl rfl bytes20b7e5)
  obtain ⟨cmp,hf⟩ := Channel.cmp64RRStep o a.atEnd.dest 0x4c 0xeb (by decide) rfl bytes20b7ec
  have b : Keep r (m+1) root 0x20b7ef := keep a.atEnd.bank cmp
  have next : R r (m+1) 3 = vaAt (j+1) := by
    rw [a.val,regs 3 (by unfold callee; decide) (by decide),cur,vaStep]
  have bound : R r (m+1) 13 = vaAt n := by
    rw [a.other 13 (by decide),regs 13 (by unfold callee; decide) (by decide),last]
  have first : R r (m+1) 14 = vaAt i := by
    rw [a.other 14 (by decide),regs 14 (by unfold callee; decide) (by decide),start]
  have bd := data.bound
  have flag : cc (stage r (m+2)) 2 = decide (j+1 < n) := by
    change flags _ = cmpSpec (R r (m+1) 3) (R r (m+1) 13) at hf
    rw [cc,hf,next,bound,condHolds_2,Refine.cmpSpec_CF,vaNat _ (by omega),vaNat _ bd,
      Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
    omega
  by_cases more : j+1 < n
  · have c : Keep r (m+2) root 0x20b7d0 := keep b.atEnd.bank
      (cond8 o b.atEnd.dest 2 0xdf true (flag.trans (decide_eq_true more)) bytes20b7ef (by decide))
    have mid := (a.trail.trans b.trail).trans c.trail
    have fr' := fr.move mid (by rw [c.regs,b.regs,a.other 4 (by decide)])
      (by rw [c.regs,b.regs,a.other 5 (by decide)])
    exact fixedLoop o c.atEnd room fr' data (run.post mid) (by rw [c.regs,b.regs,next])
      (by rw [c.regs,b.regs,bound]) (by rw [c.regs,b.regs,first]) (by omega) more
  have c : Keep r (m+2) root 0x20b7f1 := keep b.atEnd.bank
    (cond8 o b.atEnd.dest 2 0xdf false (flag.trans (decide_eq_false more)) bytes20b7ef (by decide))
  have d : Keep r (m+3) root 0x20b99c := keep c.atEnd.bank
    (jump32 o c.atEnd.dest 0x1a6 bytes20b7f1 (by decide))
  have e : Put r (m+4) root 0x20b99f 0 (R r (m+4) 14) :=
    put d.atEnd.bank (Channel.mov64RRStep o d.atEnd.dest 0x4c 0xf0 (by decide) rfl bytes20b99c)
  have g : Keep r (m+5) root 0x20ba75 := keep e.atEnd.bank (jump32 o e.atEnd.dest 0xd1 bytes20b99f (by decide))
  have post := ((((a.trail.trans b.trail).trans c.trail).trans d.trail).trans e.trail).trans g.trail
  rw [show j+1 = n from by omega] at run
  exact ⟨_,g.atEnd,fr.move post (by rw [g.regs,e.other 4 (by decide),d.regs,c.regs,b.regs,a.other 4 (by decide)])
    (by rw [g.regs,e.other 5 (by decide),d.regs,c.regs,b.regs,a.other 5 (by decide)]),
    run.post post,by rw [g.regs,e.val,d.regs,c.regs,b.regs,first]⟩
termination_by n-j
decreasing_by omega

structure Remapped (r : KernelRun) (k l : Nat) (root : Word) (s : Fin 16) (sp ret : Word)
    (i n : Nat) : Prop where
  returned : Returned r k l (afterRoot (M r k) s root) ret sp (vaAt i) (vmMask s sp i (i+n))
  phases : ∃ u m, k ≤ u ∧ l = m+8 ∧ UnmapResult r k u s i n ∧
    Maps r u m (afterRoot (M r k) s root) s (down sp 88) i (i+n)

theorem fixedMap (o : Ordinary r) (hw : ReloadReady r) (base : IsRoot root)
    (h : Here r l root 0x20b7a4) (room : Room sp 152) (low : ret.toNat < 2^32)
    (tr : Trail r k l (localStack sp)) (f : MmapFrame r k l slot sp ret)
    (si : R r l 14 = vaAt i) (size : R r l 13 = num (4096*n))
    (pos : 0 < n) (data : FixedData r k root slot i n) :
    ∃ m, Remapped r k m root slot sp ret i n := by
  obtain ⟨u,a,fr,first,sz,reset,alloc⟩ := fixedReset o hw base h (room.weaken (by decide))
    tr f si size pos data
  obtain ⟨b,fr',cur,last,start⟩ := fixedInit o a.atEnd fr first sz pos alloc.bound
  obtain ⟨m,t,finish,maps,ax⟩ := fixedLoop o b.atEnd room fr' alloc (Maps.start.post b.trail)
    cur last start (Nat.le_refl _) (by omega)
  exact ⟨_,mapsFinish o t (room.weaken (by decide)) (a.trail.widen (resetMask pos slot sp))
    finish maps low ax,u,m,a.trail.order,rfl,reset,maps⟩

end VmClock
open VmClock

theorem sys_mmap_fixed (o : Ordinary r) (hw : ReloadReady r) (base : IsRoot root)
    (h : Here r k root 0x201190) (room : Room sp 152) (ptr : R r k 4 = sp)
    (top : Contains (M r k) sp ret) (low : ret.toNat < 2^32) (di : R r k 7 = proc slot)
    (ok : ¬mmapEarly (R r k 2) (R r k 8)) (fixed : baseFixed (R r k 6) (R r k 8))
    (data : fixedOk (R r k 6) (unmapPages (R r k 2)) →
      FixedData r k root slot (unmapIndex (R r k 6)) (unmapPages (R r k 2))) :
    let n := unmapPages (R r k 2)
    ∃ l, if fixedOk (R r k 6) n then Remapped r k l root slot sp ret (unmapIndex (R r k 6)) n
      else Returned r k l root ret sp (fixedError (R r k 6)) (localStack sp) := by
  dsimp only
  obtain ⟨entry,si⟩ := mmapLate o h (room.weaken (by decide)) ptr top low di ok
  obtain ⟨_,a⟩ := mmapBranch o entry si
  rw [ite_eq_left fixed] at a
  have nz : R r k 2 ≠ 0 := fun z => ok (.inl z)
  rcases fixedStart o a low nz with ⟨bad,m,t⟩|⟨al,inside,b,ax⟩
  · exact ⟨m,by rw [ite_eq_right bad]; exact t⟩
  rcases fixedCheck o b low nz al inside ax with ⟨bad,m,t⟩|⟨good,c,fr,va,len,pos⟩
  · exact ⟨m,by rw [ite_eq_right bad]; exact t⟩
  obtain ⟨m,run⟩ := fixedMap o hw base c.atEnd room low c.trail fr (va.trans (fixedBounds good).1)
    len pos (data good)
  exact ⟨m,by rw [ite_eq_left good]; exact run⟩

end JobChannel.HTTPS.Agent.Low

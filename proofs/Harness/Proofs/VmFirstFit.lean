import Harness.Proofs.VmFoundInit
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

variable {u j : Nat}

theorem foundLoop {l j : Nat} (o : Ordinary r) (h : Here r l root 0x20b8b0)
    (room : Room sp 152) (f : MmapFrame r u l slot sp ret)
    (data : GrowData r k root slot i n) (maps : Maps r k l root slot (down sp 88) i j)
    (cur : R r l 13 + 4096 = vaAt j) (last : R r l 3 = vaAt (n-1)) (start : R r l 14 = vaAt i)
    (tag : (R r l 12).setWidth 8 = 0) (ge : i ≤ j) (lt : j < n) :
    ∃ m, Here r m root 0x20b8db ∧ MmapFrame r u m slot sp ret ∧
      Maps r k m root slot (down sp 88) i n ∧ R r m 0 = vaAt i ∧ (R r m 12).setWidth 8 = 0 := by
  have a : Put r l root 0x20b8b7 13 (R r l 13 + 4096) := put h.bank
    (hugeAddImm o h.dest 0x49 0xc5 4096 (by decide) rfl rfl bytes20b8b0)
  have fr := f.move a.trail (a.other 4 (by decide)) (a.other 5 (by decide))
  have page : R r (l+1) 13 = vaAt j := a.val.trans cur
  have arg := fr.arg o a.atEnd bytes20b8b7
  have va : Put r (l+2) root 0x20b8be 6 (R r (l+2) 13) := put arg.atEnd.bank
    (Channel.mov64RRStep o arg.atEnd.dest 0x4c 0xee (by decide) rfl bytes20b8bb)
  rw [arg.other 13 (by decide),page] at va
  obtain ⟨m,h0,run,fr',regs⟩ := mmapCall (p := 0x20b8b7) (q := 0x20b8c8) o room fr data
    (maps.post a.trail) ge lt arg va 0xffff9b1d bytes20b8be (by decide) (by decide) bytes20b8c3
    (fun atBranch flag => keep atBranch.bank (cond8 o atBranch.dest 5 0xc false flag bytes20b8c6 (by decide)))
  obtain ⟨cmp,hf⟩ := Channel.cmp64RRStep o h0.dest 0x49 0xdd (by decide) rfl bytes20b8c8
  have b : Keep r m root 0x20b8cb := keep h0.bank cmp
  have next : R r m 13 = vaAt j := (regs 13 (by unfold callee; decide) (by decide)).trans page
  have bound : R r m 3 = vaAt (n-1) := by
    rw [regs 3 (by unfold callee; decide) (by decide),a.other 3 (by decide),last]
  have first : R r m 14 = vaAt i := by
    rw [regs 14 (by unfold callee; decide) (by decide),a.other 14 (by decide),start]
  have tag' : (R r m 12).setWidth 8 = 0 := by
    rw [regs 12 (by unfold callee; decide) (by decide),a.other 12 (by decide),tag]
  have bd := data.bound
  have flag : cc (stage r (m+1)) 2 = decide (j+1 < n) := by
    change flags _ = cmpSpec (R r m 13) (R r m 3) at hf
    rw [cc,hf,next,bound,condHolds_2,Refine.cmpSpec_CF,vaNat _ (by omega),vaNat _ (by omega),
      Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
    omega
  by_cases more : j+1 < n
  · have c : Keep r (m+1) root 0x20b8b0 := keep b.atEnd.bank
      (cond8 o b.atEnd.dest 2 0xe3 true (flag.trans (decide_eq_true more)) bytes20b8cb (by decide))
    have mid := b.trail.trans c.trail
    have fr'' := fr'.move mid (by rw [c.regs,b.regs]) (by rw [c.regs,b.regs])
    exact foundLoop o c.atEnd room fr'' data (run.post mid) (by rw [c.regs,b.regs,next,vaStep])
      (by rw [c.regs,b.regs,bound]) (by rw [c.regs,b.regs,first]) (by rw [c.regs,b.regs,tag']) (by omega) more
  have c : Keep r (m+1) root 0x20b8cd := keep b.atEnd.bank
    (cond8 o b.atEnd.dest 2 0xe3 false (flag.trans (decide_eq_false more)) bytes20b8cb (by decide))
  have d : Put r (m+2) root 0x20b8d0 0 (R r (m+2) 14) :=
    put c.atEnd.bank (Channel.mov64RRStep o c.atEnd.dest 0x4c 0xf0 (by decide) rfl bytes20b8cd)
  have e : Keep r (m+3) root 0x20b8db := keep d.atEnd.bank (jump8 o d.atEnd.dest 9 bytes20b8d0 (by decide))
  have post := ((b.trail.trans c.trail).trans d.trail).trans e.trail
  rw [show j+1 = n from by omega] at run
  exact ⟨_,e.atEnd,fr'.move post (by rw [e.regs,d.other 4 (by decide),c.regs,b.regs])
    (by rw [e.regs,d.other 5 (by decide),c.regs,b.regs]),run.post post,by rw [e.regs,d.val,c.regs,b.regs,first],
    by rw [e.regs,d.other 12 (by decide),c.regs,b.regs,tag']⟩
termination_by n-j
decreasing_by omega

structure FirstMapping (r : KernelRun) (k l : Nat) (root : Word) (slot : Fin 16)
    (sp ret : Word) (i n : Nat) : Prop where
  fit : FirstFit (M r k) slot i n
  returned : Returned r k l root ret sp (vaAt i) (vmMask slot sp i (i+n))
  alloc : ∃ u m, k ≤ u ∧ l = m+8 ∧ Maps r u m root slot (down sp 88) i (i+n)

theorem foundMap (o : Ordinary r) (room : Room sp 152) (low : ret.toNat < 2^32)
    (found : Found r k l root slot sp ret i n) (pos : 0 < n)
    (data : GrowData r k root slot 8192 16112) :
    ∃ m, FirstMapping r k m root slot sp ret i n := by
  obtain ⟨a,f,cur,last,bx,tag⟩ := foundInit o found pos
  have lo := found.fit.lo
  have hi := found.fit.hi
  have data' : GrowData r k root slot i (i+n) :=
    ⟨by omega,data.fixed,fun t ge lt => data.page t (by omega) (by omega)⟩
  have top := room.hi
  have alloc := data'.low a.trail (by omega)
  obtain ⟨m,t,fr,run,ax,zero⟩ := foundLoop o a.atEnd room f.toMmapFrame alloc Maps.start cur last bx tag (Nat.le_refl _) (by omega)
  have bot := room.lo
  have addr := room.downNat 88 (by decide)
  have frame := f.advance (vmAbove run.trail alloc.bound (by omega)) fr.ptr (fr.bp.trans f.bp.symm)
  obtain ⟨w,finish,same,_⟩ := scanRestore o t frame
  rw [ite_eq_left zero] at w
  exact ⟨_,found.fit,mapsFinish o w.atEnd (room.weaken (by decide)) (a.trail.widen (fun _ e => .inl e))
    finish (run.post w.trail) low (same.trans ax),_,_,a.trail.order,rfl,run.post w.trail⟩

theorem baseFirstFit (o : Ordinary r) (a : AnonArgs r k l root 0x20b80c slot sp ret)
    (room : Room sp 152) (low : ret.toNat < 2^32)
    (nz : R r k 2 ≠ 0) (ok : baseScan (R r k 2) (R r k 8))
    (data : GrowData r k root slot 8192 16112) :
    let n := unmapPages (R r k 2)
    (noFit (M r k) slot n 16112 ∧ ∃ m, AnonArgs r k m root 0x20b8f0 slot sp ret) ∨
    ∃ m i, FirstMapping r k m root slot sp ret i n := by
  obtain ⟨b,fr,bx,sz,pos,hi⟩ := scanInit o a (room.weaken (by decide)) nz ok
  rcases scanStart o b.atEnd (room.weaken (by decide)) b.trail fr bx sz data pos hi ok.2 with
    miss|⟨m,i,found⟩
  · exact .inl miss
  · obtain ⟨u,run⟩ := foundMap o room low found pos data
    exact .inr ⟨u,i,run⟩

end VmClock
end JobChannel.HTTPS.Agent.Low

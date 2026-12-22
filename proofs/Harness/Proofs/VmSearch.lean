import Harness.Proofs.VmScanAdvance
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

def ScanResult (r : KernelRun) (k : Nat) (root : Word) (s : Fin 16) (sp ret : Word) (n : Nat) :=
  (noFit (M r k) s n 16112 ∧ ∃ m, AnonArgs r k m root 0x20b8f0 s sp ret) ∨
  ∃ m i, Found r k m root s sp ret i n

theorem scanSearch {l j c : Nat} (o : Ordinary r) (h : Here r l root 0x20b860)
    (room : Room sp 104) (tr : Trail r k l (localStack sp))
    (s : ScanRegs r k l slot sp ret j n c)
    (miss : noFit (M r k) slot n (j+1))
    (next : j+1 < 16112 → Scanning (M r k) slot (j+1) n c)
    (data : GrowData r k root slot 8192 16112) (hi : n ≤ 512) (bd : j < 16112)
    (mode : ¬mapFixed (R r k 8)) : ScanResult r k root slot sp ret n := by
  rcases scanAdvance o h tr s bd mode with ⟨stop,exit⟩|⟨more,a,u,tag⟩
  · rw [stop] at miss
    exact .inl ⟨miss,_,exit⟩
  have state := next more
  have ge := state.lo
  obtain ⟨b,f,ax,regs⟩ := scanProbe o a.atEnd room a.trail u.toScanFrame u.bx
    (data.page (j+1) (by omega) more) 0xffff9af4 bytes20b870 bytes20b874 bytes20b877 (by decide) (by decide)
  obtain ⟨d,count,eq⟩ := scanCheck o b.atEnd ax
    ((regs 13 (by unfold callee; decide) (by decide)).trans u.count)
    ((regs 15 (by unfold callee; decide) (by decide)).trans u.size) state.lt hi
  have prior := b.trail.after d.trail
  have fr := f.move d.trail (eq 4 (by decide) (by decide)) (eq 5 (by decide) (by decide))
  have same (x : BitVec 5) (hx : callee x) (ne : x ≠ 4) (nz : x ≠ 0) (nx : x ≠ 13) :
      R r (l+4+29+6) x = R r (l+4) x := (eq x nx nz).trans (regs x hx ne)
  have bx := (same 3 (by unfold callee; decide) (by decide) (by decide) (by decide)).trans u.bx
  have sz := (same 15 (by unfold callee; decide) (by decide) (by decide) (by decide)).trans u.size
  by_cases matchLen : nextCount (M r k) slot (j+1) c = n
  · rw [ite_eq_left matchLen] at d
    have fit := state.found matchLen
    have idx := fit.lo
    exact .inr ⟨_,_,fit,⟨d.atEnd,prior⟩,fr,by rw [bx,show j+1+1-n+n-1 = j+1 by omega],sz,
      by rw [same 12 (by unfold callee; decide) (by decide) (by decide) (by decide),tag]⟩
  rw [ite_eq_right matchLen] at d
  obtain ⟨miss',next'⟩ := state.missed matchLen
  exact scanSearch o d.atEnd room prior
    ⟨fr,bx,count,(same 14 (by unfold callee; decide) (by decide) (by decide) (by decide)).trans u.limit,sz⟩
    miss' next' data hi more mode
termination_by 16112-j
decreasing_by omega

theorem scanStart (o : Ordinary r) (h : Here r l root 0x20b830)
    (room : Room sp 104) (tr : Trail r k l (localStack sp))
    (s : ScanFrame r k l slot sp ret) (bx : R r l 3 = vaAt 8192) (size : R r l 15 = num (4096*n))
    (data : GrowData r k root slot 8192 16112) (pos : 0 < n) (hi : n ≤ 512)
    (mode : ¬mapFixed (R r k 8)) : ScanResult r k root slot sp ret n := by
  have state : Scanning (M r k) slot 8192 n 0 := Scanning.initial pos
  obtain ⟨b,f,ax,regs⟩ := scanProbe o h room tr s bx
    (data.page 8192 (by decide) (by decide)) 0xffff9b34 bytes20b830 bytes20b834 bytes20b837 (by decide) (by decide)
  obtain ⟨d,count,eq⟩ := scanFirst o b.atEnd ax
    ((regs 15 (by unfold callee; decide) (by decide)).trans size) pos hi
  have prior := b.trail.after d.trail
  have fr := f.move d.trail (eq 4 (by decide)) (eq 5 (by decide))
  have first : R r (l+29+6) 3 = vaAt 8192 := by
    rw [eq 3 (by decide),regs 3 (by unfold callee; decide) (by decide),bx]
  have sz : R r (l+29+6) 15 = num (4096*n) := by
    rw [eq 15 (by decide),regs 15 (by unfold callee; decide) (by decide),size]
  by_cases matchLen : nextCount (M r k) slot 8192 0 = n
  · rw [ite_eq_left matchLen] at d
    have fit := state.found matchLen
    have idx := fit.lo
    have e : Put r (l+29+6) root 0x20b851 12 0 := put d.atEnd.bank
      (Channel.xor32SelfRexStep o d.atEnd.dest 0x45 0xe4 (by decide) rfl rfl bytes20b84e)
    have g : Keep r (l+29+7) root 0x20b893 := keep e.atEnd.bank
      (jump8 o e.atEnd.dest 0x40 bytes20b851 (by decide))
    have post := e.trail.trans g.trail
    exact .inr ⟨_,_,fit,⟨g.atEnd,prior.after post⟩,fr.move post
      (by rw [g.regs,e.other 4 (by decide)]) (by rw [g.regs,e.other 5 (by decide)]),
      by rw [g.regs,e.other 3 (by decide),first,show 8192+1-n+n-1 = 8192 by omega],
      by rw [g.regs,e.other 15 (by decide),sz],by rw [g.regs,e.val]; rfl⟩
  rw [ite_eq_right matchLen] at d
  obtain ⟨miss,next⟩ := state.missed matchLen
  have e : Put r (l+29+6) root 0x20b85a 14 (R r (l+29+6) 3 + 0x1eeefff) := put d.atEnd.bank
    (Channel.lea64Step o d.atEnd.dest 0x4c (by decide) 6 (.base 3 (.d32 0x1eeefff))
      (by decide) rfl rfl bytes20b853)
  have g := scanNop o e.atEnd
  have post := e.trail.trans g.trail
  exact scanSearch o g.atEnd room (prior.after post)
    ⟨fr.move post (by rw [g.regs,e.other 4 (by decide)]) (by rw [g.regs,e.other 5 (by decide)]),
      by rw [g.regs,e.other 3 (by decide),first],by rw [g.regs,e.other 13 (by decide),count],
      by rw [g.regs,e.val,first]; rfl,by rw [g.regs,e.other 15 (by decide),sz]⟩
    miss next data hi (by decide) mode

end VmClock
end JobChannel.HTTPS.Agent.Low

import Kernel.Proofs.FlowCertTransportEarlyHighJournal

namespace Kernel.Proofs.Direct.NetRun.Early.High.Guard
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open Kernel.Proofs.Direct
open Kernel.Proofs.Direct.HighCopy
open Kernel.Proofs.Direct.HighCert (OffKey)
open Kernel.Proofs.Direct.NetRun.Early.Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.HighCertBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {s ret dst d src a : Addr} {x y : View} {n i : Nat}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem zero_cycle_high (h : ZeroCaller s ret dst d x) (dest : OffKey w d 4096)
    (log : ∀ k, k < 4096 → J (d + bump k) 0)
    (hi : i < 512) (loop : ZeroLoop x s dst d i y) :
    Guard w D J 4 y (ZeroLoop x s dst d (i+1)) := by
  have pc : y.pc = 0x206f70 := loop.pc.trans (by simp [ZeroPage.next,Nat.ne_of_lt hi])
  have area : HighCert.Store x.ram dst d 4096 := ⟨.inl h.high,h.present⟩
  have stable : Stable D (ZeroPage.offset d i) 8 :=
    high_stable (h.high.sub (8*i) 8 (by omega))
  apply Guard.atPc pc
  refine Guard.memory (Early.dirStamp (HighCert.Site D) _ _
    (HighCert.ip206f70 (ZeroPage.offset d i) stable) rfl (by intro _ _; rfl) rfl)
    (HighCert.Form.storeImm_public _ _ _ (dest.sub (8*i) 8 (by omega))) rfl ?_ ?_ ?_ fun _ => ?_
  · direct_regs [HighCert.Form.storeImm,loop.ptr,loop.index,scaled]
    exact (area.keep loop.keep).sub (8*i) 8 (by omega)
  · intro _ p v mem _
    obtain ⟨k,hk,rfl,rfl⟩ := zero_log (d := d) hi mem
    exact log k hk
  · intro _
    apply Early.Journal.offCounters
    intro p v mem
    obtain ⟨k,hk,rfl,_⟩ := zero_log (d := d) hi mem
    have high : 2^32 ≤ (d + bump k).toNat := (h.high.byte hk).1
    omega
  · exact Guard.ofGuard (zeroTail h hi loop)

theorem kzero_page (h : ZeroCaller s ret dst d x) (dest : OffKey w d 4096)
    (log : ∀ k, k < 4096 → J (d + bump k) 0) (hs : 0x1220000 ≤ s.toNat) :
    Guard w D J 2060 x (ZeroPost s ret dst d x) :=
  (Guard.ofGuard (zeroStart h hs)).bind (k := 2050) fun _ start =>
    (Guard.iterate (ZeroLoop x s dst d) (fun hi => zero_cycle_high h dest log hi)
      512 rfl start).bind (k := 2) fun _ done => Guard.ofGuard (zeroRestore h done)

theorem fill_cycle_high (h : FillCaller s ret dst d n x) (dest : OffKey w d n)
    (log : ∀ k, k < n → J (d + bump k) (Fill.value x))
    (hi : i < n) (loop : FillLoop x s dst d n i y) :
    Guard w D J 4 y (FillLoop x s dst d n (i+1)) := by
  have pc : y.pc = 0x206f00 := loop.pc.trans (by simp [Fill.next,Nat.ne_of_lt hi])
  have high := h.high (by omega)
  have area : HighCert.Store x.ram dst d n := ⟨.inl high,h.present⟩
  have index : y.regs[1] = bump i := loop.index.trans (ite_eq_right (by omega))
  have srcReg := loop.regs 6 (by decide) (by decide)
  apply Guard.atPc pc
  refine Guard.memory (Early.dirStamp (HighCert.Site D) _ _
    (HighCert.ip206f00 (d+bump i) (high_stable high i hi)) rfl (by intro _ _; rfl) rfl)
    (HighCert.Form.store8X_public _ _ _ (dest.sub i 1 hi)) rfl ?_ ?_ ?_ fun _ => ?_
  · direct_regs [HighCert.Form.store8X,loop.ptr,index]
    exact (area.keep loop.keep).sub i 1 hi
  · intro _ p v mem _
    change (p,v) ∈ (Write.store (d+bump i) (y.regs[6].setWidth 8)).journal at mem
    rw [srcReg] at mem
    obtain ⟨rfl,rfl⟩ := fill_log (x := x) (d := d) (i := i) mem
    exact log i hi
  · intro _
    apply Early.Journal.offCounters
    intro p v mem
    change (p,v) ∈ (Write.store (d+bump i) (y.regs[6].setWidth 8)).journal at mem
    rw [srcReg] at mem
    obtain ⟨rfl,_⟩ := fill_log (x := x) (d := d) (i := i) mem
    have bound : 2^32 ≤ (d + bump i).toNat := (high.byte hi).1
    omega
  · direct_regs [HighCert.Form.store8X,srcReg]
    exact Guard.ofGuard (fillTail h hi loop)

theorem memset (h : FillCaller s ret dst d n x) (dest : OffKey w d n)
    (log : ∀ k, k < n → J (d + bump k) (Fill.value x)) (hs : 0x1220000 ≤ s.toNat) :
    Guard w D J (Fill.cost n) x (FillPost s ret dst d n x) :=
  (Guard.ofGuard (fillEntry h hs)).bind fun _ start =>
    (Guard.iterate (FillLoop x s dst d n) (fun hi => fill_cycle_high h dest log hi)
      n (Nat.zero_add n) start).bind fun _ done => Guard.ofGuard (fillRestore h done)

theorem zero_small_with {u : Fin 16} (hw : valid w) (ip : x.pc = 0x205480)
    (sp : x.regs[4] = s+16) (stack : Inside Workspace s 16)
    (back : UserRun.SlotBacked x.ram u) {t : Nat} (ht : t < 32) (l : Fin 512)
    (arg : x.regs[7] = SlotMap.base4K u t l) (hs : 0x1220000 ≤ s.toNat)
    (log : ∀ j, j < 4096 → J (SlotMap.base4K u t l + bump j) 0) :
    let p := SlotMap.base4K u t l
    Guard w D J 2061 x (Zeroed s 0x205485 (kva p) p x) :=
  (Guard.ofGuard (smallCall ip sp stack back ht l arg hs)).bind (k := 2060) fun _ c =>
    (Guard.kzero_page c.entry (HighCert.safeSmall hw u ht l).offKey log hs).weaken
      fun _ post => c.finish sp post

end Kernel.Proofs.Direct.NetRun.Early.High.Guard
